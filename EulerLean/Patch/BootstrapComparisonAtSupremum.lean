import EulerLean.Patch.BootstrapPhysicalComparisonTrace
import EulerLean.Patch.BootstrapDelayedComparison
import EulerLean.Patch.BootstrapJointMaterialAtSupremum

/-! A single physical phase and graph recover the earlier comparisons on every
query preceding the contact. Their closed normalized interval gives the delayed
comparison without presupposing a regime at the contact. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonAtSupremum
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 BootstrapSectionTimes Definition41 BootstrapSectionRestriction
open BootstrapJointMaterialAtSupremum BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open scoped Topology

variable {q L κ H te T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ} {K:Parameters}
variable {C:BootstrapRegimeGeometry.Constants} {B:Constants} {r:Reference} {Φ:Phases n} {G:Graphs n}

theorem earlier_at (h3:3≤q) (hH:H∈Ioc (0:ℝ) 1) (hT:H≤T) (p:Paths h hκ K B n H T Φ G)
    (old:∀u∈Ico (0:ℝ) H,Regime C B r h u) (hte:0≤te) {t:ℝ} (ht:t∈Ico (0:ℝ) H)
    (act:Active C h H n te t):At C B h n Φ G te t:=by
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.le⟩
  have prior:=old t ht
  obtain ⟨Ψ,F,tracks⟩:=prior.2.2.choose_spec.2.2.2 n act.1
  have hit:outgoing q L N (n+1) t C.hStar C.Rout (tags h)=some te:=by
    rw [outgoing_prefix h h3 ht.1 unit ht.2.le]
    exact clip_some.mpr ⟨act.2.1,act.2.2.1⟩
  have localAct:Active C h t n te t:=⟨act.1,hit,act.2.2.1,(inStage_prefix h h3 ht.1 unit ht.2.le 1 .chart le_rfl).mpr act.2.2.2⟩
  have atTime:=tracks te t ⟨ht.1,le_rfl⟩ localAct
  have same:BootstrapPhysicalComparisonTrace.OnInterval q L te t Ψ Φ F G:=by
    refine ⟨fun j m=>(p.oldPhase t htH Ψ atTime.1 j m).mono (Icc_subset_Icc hte le_rfl),?_⟩
    intro u hu
    exact p.oldGraph u ⟨hte.trans hu.1,hu.2.trans ht.2.le⟩ F (atTime.2.1 u hu)
  exact BootstrapPhysicalComparisonTrace.old_at same ⟨act.2.2.1,le_rfl⟩ atTime
    (BootstrapComparisonOpenness.phase_mono p.lift.phase (ht.2.le.trans hT))
    (fun u hu=>p.graphs u ⟨hte.trans hu.1,hu.2.trans (ht.2.le.trans hT)⟩)

theorem analytic (h3:3≤q) (hH:H∈Ioc (0:ℝ) 1) (hT:H≤T) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (p:Paths h hκ K B n H T Φ G) (past:∀u∈Ico (0:ℝ) H,Regime C B r h u)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H) (hte:0≤te):
    Analytic B h te ((H-te)/tau q L n) Φ G:=by
  let P:=fun m:Fin 2=>actualParameters q L (tags h m) n (Φ (Fin.last n) m)
  let shapes:=fun t:ℝ=>((P 1 t).1,(P 0 t).1)
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have sub:=Icc_subset_Icc (le_refl (0:ℝ)) hT
  have cp (m:Fin 2):ContinuousOn (P m) (Icc 0 H):=(p.lift.parameters (Fin.last n) m).mono sub
  have cont:ContinuousOn shapes (Icc 0 H):=(cp 1).fst.prodMk (cp 0).fst
  have old:MapsTo shapes (Ico 0 H) (smallSaddleBox×ˢsmallSaddleBox):=by
    intro t ht
    have ch:inStage q L N n t C.hStar C.Rout (tags h) 1 .chart t:=
      (inStage_prefix h h3 ht.1 unit ht.2.le 1 .chart le_rfl).mpr (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le 1)
    have row:=BootstrapCoarserCharts.chart_rows (past t ht) hu hδ le_rfl ch
      (BootstrapComparisonOpenness.phase_mono p.lift.phase (ht.2.le.trans hT)) (Fin.last n) t ⟨ht.1,le_rfl⟩
    exact ⟨(row 1).2.1,(row 0).2.1⟩
  have cl:=closure_Ico hH.1.ne
  have box:MapsTo shapes (Icc 0 H) (smallSaddleBox×ˢsmallSaddleBox):=by
    simpa only [cl,(isCompact_smallSaddleBox.prod isCompact_smallSaddleBox).isClosed.closure_eq] using
      old.closure_of_continuousOn (cl ▸ cont)
  let τ:=tau q L n
  have pos:0<τ:=tau_pos ..
  have clock:Continuous (time te τ):=by unfold time;fun_prop
  have map:MapsTo (time te τ) (Icc 0 ((H-te)/τ)) (Icc 0 H):=by
    intro v hv
    have hb:=(le_div_iff₀ pos).mp hv.2
    exact ⟨add_nonneg hte (mul_nonneg pos.le hv.1),by change te+τ*v≤H;linarith only [hb,mul_comm τ v]⟩
  have a:ContinuousOn (rate h te n Φ) (Icc 0 ((H-te)/τ)):=
    (SourceSaddleRateDifference.continuousOn_effectiveRate.comp cont box).comp clock.continuousOn map
  exact ⟨a.integrableOn_Icc,((cp 1).sub (cp 0)).comp clock.continuousOn map,p.coordinate.comp clock.continuousOn (map.mono_right sub)⟩

theorem delayed_at (h3:3≤q) (hH:H∈Ioc (0:ℝ) 1) (hT:H≤T) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (p:Paths h hκ K B n H T Φ G) (past:∀u∈Ico (0:ℝ) H,Regime C B r h u) (hte:te∈Ico (0:ℝ) H)
    (act:Active C h H n te H):At C (BootstrapDelayedComparison.delayed B) h n Φ G te H:=by
  have hb:=(past 0 ⟨le_rfl,hH.1⟩).2.2.choose_spec.2.2.1
  apply BootstrapDelayedComparison.at_contact hte.2 hb (BootstrapComparisonOpenness.phase_mono p.lift.phase hT)
    (fun u hu=>p.graphs u ⟨hte.1.trans hu.1,hu.2.trans hT⟩) (analytic h3 hH hT hu hδ p past act.2.2.2 hte.1)
  intro t ht
  exact earlier_at h3 hH hT p past hte.1 ⟨hte.1.trans ht.1,ht.2⟩
    ⟨act.1,act.2.1,ht.1,BootstrapCoarserCharts.charts_on_prefix act.2.2.2 le_rfl ht.2.le 1⟩

end EulerLean.Patch.BootstrapComparisonAtSupremum
