import EulerLean.Patch.BootstrapComparisonOpenness
import EulerLean.Patch.BootstrapOpenSaddleRate
import EulerLean.Patch.BootstrapCoarserCharts

/-! Continuity of the physical difference, finite coarser maximum and genuine
averaged rate on a strictly larger time interval. The small boxes are needed
only on the old chart. The extended history uses its own canonical coordinates. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonAnalyticExtension
open Set Filter MeasureTheory Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open scoped Topology

variable {q L H U te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {B:BootstrapRegimeComparison.Constants}
variable {C:BootstrapRegimeGeometry.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n}

theorem analytic_on_right (hg:Regime C B r h H) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hte:te∈Icc (0:ℝ) H) (hU:H<U) (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H)
    (hΦ:PhaseData h n Φ U)
    (params:∀m:Fin 2,ContinuousOn (actualParameters q L (tags h m) n (Φ (Fin.last n) m)) (Icc 0 U))
    (coarse:ContinuousOn (coordinateMaximum q L B.κ B.Λ (tags h) n Φ G) (Icc 0 U)):
    ∃V∈Ioc H U,Analytic B h te ((V-te)/tau q L n) Φ G:=by
  let p:=fun m:Fin 2=>actualParameters q L (tags h m) n (Φ (Fin.last n) m)
  let shapes:=fun t:ℝ=>((p 1 t).1,(p 0 t).1)
  have ct:ContinuousOn shapes (Icc 0 U):=(params 1).fst.prodMk (params 0).fst
  have past:∀t∈Icc (0:ℝ) H,shapes t∈BootstrapOpenSaddleRate.Domain:=by
    intro t ht
    have row:=BootstrapCoarserCharts.chart_rows hg hu hδ le_rfl hc (BootstrapComparisonOpenness.phase_mono hΦ hU.le) (Fin.last n) t ht
    exact BootstrapOpenSaddleRate.box_subset ⟨(row 1).2.1,(row 0).2.1⟩
  have hH:=hte.1.trans hte.2
  have near:∀ᶠt in 𝓝[Icc (0:ℝ) U] H,shapes t∈BootstrapOpenSaddleRate.Domain:=
    (ct H ⟨hH,hU.le⟩).eventually (BootstrapOpenSaddleRate.isOpen_domain.mem_nhds (past H ⟨hH,le_rfl⟩))
  obtain ⟨V,hV,future⟩:=BootstrapComparisonOpenness.right_interval hH hU near
  let τ:=tau q L n
  have hτ:0<τ:=tau_pos ..
  let S:=(V-te)/τ
  let clock:=time te τ
  have hClock:Continuous clock:=by unfold clock time;fun_prop
  have hm:MapsTo clock (Icc 0 S) (Icc 0 V):=by
    intro z hz
    refine ⟨add_nonneg hte.1 (mul_nonneg hτ.le hz.1),?_⟩
    have ht:=((le_div_iff₀ hτ).mp hz.2)
    change te+τ*z≤V
    linarith only [show z*τ≤V-te from ht,mul_comm z τ]
  have hv:MapsTo shapes (Icc 0 V) BootstrapOpenSaddleRate.Domain:=by
    intro t ht
    by_cases hle:t≤H
    · exact past t ⟨ht.1,hle⟩
    · exact future t ⟨(lt_of_not_ge hle).le,ht.2⟩
  have sub:=Icc_subset_Icc (le_refl (0:ℝ)) hV.2
  have rateCont:ContinuousOn (rate h te n Φ) (Icc 0 S):=
    (BootstrapOpenSaddleRate.effective_continuous.comp (ct.mono sub) hv).comp hClock.continuousOn hm
  exact ⟨V,hV,rateCont.integrableOn_Icc,((params 1).sub (params 0)).comp hClock.continuousOn (hm.mono_right sub),
    coarse.comp hClock.continuousOn (hm.mono_right sub)⟩

end EulerLean.Patch.BootstrapComparisonAnalyticExtension
