import EulerLean.Patch.BootstrapCommonGraphs
import EulerLean.Patch.BootstrapCoarserGraphIdentification
import EulerLean.Patch.BootstrapInitialComparison

/-! Strict improvement of the large-strip graph guard in Definition 4.1.
The graph reconstructed from the original circular patch has the same Fourier
coefficients as every stored graph on the closed comparison interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStrictGraphGuards
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapSectionTimes BootstrapRegimeComparison WeightedWienerSpace CircularMultiplier

theorem eventually_on_chart {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants),
    C.positive → B.admissible → C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 →
    4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ → K.Cg≤B.Cg →
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T t:ℝ} {r:Reference} {G:Graphs n},
      Regime C B r h H → T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      t∈Icc (0:ℝ) T → GraphData B h n G t → ∀(j:Fin n) (i:Fin 4) (mode:Fin 2),
        let s:=t/tau q L j
        let η:=eta q L j
        let f:=coefficients (weight (B.κ/4) 1) (G j i mode (s/η^2))
        wienerNorm (B.κ-B.Λ*s) 1 f≤K.Cg*η^2 ∧ K.Cg*η^2<2*B.Cg*η^2 := by
  dsimp only
  intro q h3 C B hC hB hcs hu hδ ha hk hw hΛ hCg
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have kv:K.valid κ:=BootstrapCommonGraphs.valid hκ hκmax
  have hτ:=kv.2.2.2.2.2.2.2.2.1
  have hJ:=kv.2.2.2.2.2.2.2.2.2.2.2.1
  have hg1:=kv.2.2.2.2.2.2.2.2.2.2.1
  have hs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hC.2.2.2.2.2.2.2.1.le
  filter_upwards [BootstrapCommonGraphs.histories hκ hκmax h3 C hC hcs hu hδ ha hk,
    BootstrapCoarserClock.eventually_short h3 C B hs hτ,
    BootstrapCoarserGraphIdentification.eventually_cap h3 hJ] with L hist short cap
  intro N n hq h H T t r G reg hT chart ht hG j i mode
  have hBpos:=hB.2.2.2.2.1
  refine ⟨?_,mul_lt_mul_of_pos_right (show K.Cg<2*B.Cg by linarith only [hCg,hBpos]) (sq_pos_of_pos (eta_pos q L j))⟩
  rcases eq_or_lt_of_le hT.1 with hz|hp
  · have htz:t=0:=le_antisymm (ht.2.trans hz.ge) ht.1
    subst t
    have hf:=graph_coefficients hG j i mode
    have hzero:=graph_coefficients (BootstrapInitialComparison.graph_data hB h n) j i mode
    rw [←hf,hzero]
    simp only [coefficients,lp.coeFn_zero,Pi.zero_apply,norm_zero,mul_zero,wienerNorm,tsum_zero]
    exact mul_nonneg (zero_le_one.trans hg1) (sq_nonneg _)
  · obtain ⟨G₀,physical⟩:=hist reg hp hT.2 chart
    have hshort: t/tau q L j≤K.τStar := (short reg hT chart j j.isLt t ht).le
    have htime:t≤1:=ht.2.trans (hT.2.trans reg.2.2.choose_spec.2.1.1.2)
    have he:=BootstrapCoarserGraphIdentification.identify h3 physical ht htime hw hG j (cap j) hshort i mode
    have hbound:=(BootstrapCoarserGraphIdentification.profile h3 physical ht htime j (cap j) hshort i mode).2.2
    simpa only [hw,hΛ,←he] using hbound

end EulerLean.Patch.BootstrapStrictGraphGuards
