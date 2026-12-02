import EulerLean.Patch.BootstrapInitialRegime
import EulerLean.Patch.BootstrapRetainedGraphExtension
import EulerLean.Patch.BootstrapComparisonAnalyticExtension
import EulerLean.Patch.BootstrapComparisonDonorEntrance

/-! On the first ordinary receiver the true measured donor time is zero.
The disk graphs, anchored real phases and each original weighted supremum
exist together on a positive prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialReceiverNeighborhood
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison BootstrapSectionTimes Definition41
open BootstrapCommonGraphs BootstrapComparisonOpenness BootstrapComparisonDonorEntrance BootstrapInitialSections

theorem eventually_on_right {q κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (B:Constants) (hC:C.positive) (hB:B.admissible)
    (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hw:B.κ=κ) (hl:B.Λ=(selected hκ hκmax).Λ) (hCg:(selected hκ hκmax).Cg≤B.Cg):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {r:Reference} {ψ:ℝ},
    Regime C B r h 0 → Prepared h C.BRef (r.orbit r.Ta) ψ → n<N →
    ∃T∈Ioc (0:ℝ) 1,∃(Φ:Phases n)(G:Graphs n),
      PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G 0=0 ∧
      ∀t∈Icc (0:ℝ) T,At C B h n Φ G 0 t:=by
  have pos:=hC
  obtain ⟨_,_,hh,_,_,_,_,_,_,_,_,_,_,_,_,hRef,_⟩:=pos
  filter_upwards [BootstrapRetainedGraphExtension.eventually_right hκ hκmax h3 C B hC hB hcs hu hδ ha hk hw hl hCg,
    BootstrapComparisonEarlyAmplitude.eventually_epsilon_lt h3 hh,
    BootstrapComparisonEarlyAmplitude.eventually_epsilon_lt h3 zero_lt_one,
    ReferenceBox.eventually_all_small h3 hRef.le (by norm_num:(0:ℝ)<1/16),eventually_ge_atTop (Real.log 8)]
    with L extend hsmall hone width hL
  intro N n hq h r ψ reg prep hn
  have z:(0:ℝ)∈Icc 0 0:=⟨le_rfl,le_rfl⟩
  have chart:inStage q L N n 0 C.hStar C.Rout (tags h) 1 .chart 0:=by
    refine Or.inr ⟨hn,?_⟩
    intro te hit
    rw [(ordinary prep h3 hh hn).1] at hit
    contradiction
  let Φ:Phases n:=fun _ _ _=>0
  let G:Graphs n:=fun _ _ _ _=>0
  have hΦ:PhaseData h n Φ 0:=BootstrapInitialComparison.phase_data prep h3 (fun j=>(width.2 j).le) hn
  have hG:∀t∈Icc (0:ℝ) 0,GraphData B h n G t:=by simpa [G] using BootstrapInitialComparison.graph_data hB h n
  obtain ⟨U,hU,Ψ,F,p⟩:=extend reg chart zero_lt_one (le_refl 0) Φ G hΦ hG
  obtain ⟨V,hV,raw⟩:=BootstrapComparisonAnalyticExtension.analytic_on_right reg hu hδ z hU.1 chart
    p.phase (fun m=>p.parameters (Fin.last n) m) p.maximum_continuous
  have zero:=BootstrapStoredEntrance.zero h3 (BootstrapOriginalLowerData.of_prepared h3 prep hn).1 hB
    (phase_mono p.phase hU.1.le) (p.material 0 ⟨le_rfl,hU.1.le⟩)
  have tol:0<entranceAllowance B:=lt_min zero_lt_one (lt_min (hB.1.trans hB.2.1)
    (lt_min (div_pos hB.2.2.1 (by norm_num)) hB.2.2.2.1))
  have strict:=strict_of_entrance (Φ:=Ψ) (G:=F) h3 hL hB (hsmall n) (hone n)
    (zero.le.trans (mul_pos tol (epsilon_pos (L_pos_of_log_eight_le hL) q n)).le)
  have age:(0:ℝ)/tau q L n≤B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n:=by
    rw [zero_div]
    have clock:=hB.2.2.2.2.2.2.2.2.2.2
    positivity [L_pos_of_log_eight_le hL,timeRatio_pos q L n]
  obtain ⟨W,hW,paid⟩:=on_right (H:=0) (te:=0) le_rfl hV.1 (phase_mono p.phase hV.2)
    (fun t ht=>p.material t ⟨ht.1,ht.2.trans hV.2⟩) raw (by simpa using strict) age
  exact ⟨W,⟨hW.1,hW.2.trans (hV.2.trans hU.2)⟩,Ψ,F,zero,paid⟩

end EulerLean.Patch.BootstrapInitialReceiverNeighborhood
