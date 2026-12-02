import EulerLean.Patch.WienerAreaTangentUniqueness

/-!
# Genuine local radial-constraint time derivative

Frozen source PDF p.82,(7.14), and pp.84--86. Only a high-mode GERM
is required at the queried time. The genuine high projection agrees
with the ORIGINAL path on a real neighborhood before its actual jet
is transferred. The existing radial-chart chain and infinitesimal
constraint proof then apply to that same local path and SAME chart.
No high-mode condition outside that neighborhood, assigned radial jet,
normal/PDE equation, patch transport, forcing modification or time-endpoint
jet is inserted. This is local Wiener calculus for later restart use.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerLocalConstraintTimeDerivative
open Set Filter WeightedWienerSpace WienerProjections WienerAreaChartAnalytic
open WienerAreaChart WienerAreaTangentUniqueness
open scoped Topology
local notation "E" => Space ℤ

/-- The original local high path has its true radial jet and both actual
linearized source constraints, with no outside-time high-mode premise. -/
theorem at_time {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℝ → E} {g' : E} {t : ℝ}
    (hD : HasDerivAt g g' t) (hSmall : ‖g t‖ < 1/64)
    (hHigh : ∀ᶠ s in 𝓝 t, low (g s)=0) :
    let r := WienerChartProfileConvergence.radialState hρ (g t)
    let k := shapeDifferential hρ (coordinate hρ (g t))
      (fderiv ℂ (coordinate hρ) (g t) g')
    HasDerivAt (fun s => WienerChartProfileConvergence.radialState hρ (g s)) k t ∧
      low g'=0 ∧ constraintDifferential hρ r k=0 ∧ high (areaDifferential hρ r k)=g' := by
  let r := WienerChartProfileConvergence.radialState hρ (g t)
  let k := shapeDifferential hρ (coordinate hρ (g t))
    (fderiv ℂ (coordinate hρ) (g t) g')
  let G := fun s => high (g s)
  have hGerm : G =ᶠ[𝓝 t] g := by
    filter_upwards [hHigh] with s hs
    have hh := low_add_high (g s)
    simpa only [hs,zero_add] using hh
  have hGt : G t=g t := hGerm.self_of_nhds
  have hDG : HasDerivAt G g' t := hD.congr_of_eventuallyEq hGerm
  have hGlobal (s : ℝ) : low (G s)=0 := low_high_zero (g s)
  have hTangent : constraintDifferential hρ r k=0 ∧ high (areaDifferential hρ r k)=g' := by
    have hh := actual_chart_tangent hρ hDG (by rw [hGt]; exact hSmall) hGlobal
    simpa only [hGt] using hh
  have hLow : low g'=0 := by rw [←hTangent.2,low_high_zero]
  exact ⟨hasDerivAt_radialState hρ hD hSmall,hLow,hTangent⟩

end EulerLean.Patch.WienerLocalConstraintTimeDerivative
