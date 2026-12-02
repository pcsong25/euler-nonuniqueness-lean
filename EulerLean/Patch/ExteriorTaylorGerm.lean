import EulerLean.Patch.WienerSourceNormalRate

/-!
# Original exterior forcing depends only on the actual spatial germ

Source PDF p.85. Literal antiholomorphic Taylor coefficients and the
actual chart forcing are unchanged when the two actual exterior fields
agree on a neighborhood of the SAME center. The genuine iterated complex
derivative congruence is used; no assigned Taylor expansion, derivative
regularity, force jet, time extension or contour equation is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ExteriorTaylorGerm
open Filter WeightedWienerSpace
open scoped Topology

theorem coefficient_eq {V W:Plane→Plane} {b:Plane} (h:V =ᶠ[𝓝 b] W) (n:ℕ):
    ExteriorTaylorCoefficients.coefficient V b n=ExteriorTaylorCoefficients.coefficient W b n:=by
  have hc:(fun z=>star (V z)) =ᶠ[𝓝 b] (fun z=>star (W z)):=h.mono (fun _ hz=>congrArg star hz)
  unfold ExteriorTaylorCoefficients.coefficient
  rw [hc.iteratedDeriv_eq n]

theorem normalizedCoefficient_eq {V W:Plane→Plane} {b:Plane} (h:V =ᶠ[𝓝 b] W) (η:ℝ):
    ExteriorTaylorCoefficients.normalizedCoefficient η V b=
      ExteriorTaylorCoefficients.normalizedCoefficient η W b:=by
  funext n
  unfold ExteriorTaylorCoefficients.normalizedCoefficient
  rw [coefficient_eq h n]

theorem forcing_eq {ρ:ℝ} (hρ:0≤ρ) {V W:Plane→Plane} {b:Plane}
    (h:V =ᶠ[𝓝 b] W) (η:ℝ) (g:Space ℤ):
    WienerSourceNormalRate.forcing hρ η V b g=WienerSourceNormalRate.forcing hρ η W b g:=by
  unfold WienerSourceNormalRate.forcing
  rw [normalizedCoefficient_eq h η]

end EulerLean.Patch.ExteriorTaylorGerm
