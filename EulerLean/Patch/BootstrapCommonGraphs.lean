import EulerLean.Patch.BootstrapCoarserGraphHistory

/-! One common parameter choice for all native Section 5 graph estimates. Its
history exists on every current positive chart prefix, with a scale fixed before the cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCommonGraphs
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry BootstrapRegimeComparison BootstrapSectionTimes Definition41 BootstrapCoarserGraphHistory

def selected {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) : Parameters :=
  (exists_producer hκ hκmax).choose

theorem valid {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) : (selected hκ hκmax).valid κ :=
  (exists_producer hκ hκmax).choose_spec.1

theorem producer {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) : (selected hκ hκmax).produces hκ :=
  (exists_producer hκ hκmax).choose_spec.2

theorem histories {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀C:BootstrapRegimeGeometry.Constants,C.positive → C.cstar=1/8 →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
        {B:BootstrapRegimeComparison.Constants} {r:Reference},Regime C B r h H →
        0<T → T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        ∃G:Graphs n,Data h hκ K n T G :=
  histories_of_producer (valid hκ hκmax) (producer hκ hκmax)

end EulerLean.Patch.BootstrapCommonGraphs
