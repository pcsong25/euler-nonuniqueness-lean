import EulerLean.Vortex.ReceiverIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Actual differentiation of the moving receiver coordinates

Source: proof of Proposition 2.4, original PDF p.19. The physical clock is
t=tin+τs. Rotating coordinates contribute their own angular velocity;
the exterior gradient acquires τ and no length factor.
-/

noncomputable section

namespace EulerLean.Vortex.MovingFrame

open SignedMoment

def coordinates (d θ : ℝ) (x : Plane) : Plane :=
  d⁻¹ • rotation (Circle.exp (-θ)) x

theorem hasDerivAt_coordinates {θ : ℝ → ℝ} {x : ℝ → Plane} {s θ' d : ℝ} {v : Plane}
    (hθ : HasDerivAt θ θ' s) (hx : HasDerivAt x v s) :
    HasDerivAt (fun t => coordinates d (θ t) (x t))
      (-θ' • perp (coordinates d (θ s) (x s)) +
        d⁻¹ • rotation (Circle.exp (-θ s)) v) s := by
  have he := ((hθ.neg.ofReal_comp).mul_const Complex.I).cexp
  have h := (he.mul hx).const_smul d⁻¹
  have heq : (fun t => coordinates d (θ t) (x t)) =
      (fun t => d⁻¹ • (Complex.exp ((-θ t : ℝ) * Complex.I) * x t)) := by
    funext t
    simp only [coordinates, rotation_apply, Circle.coe_exp]
  rw [heq]
  apply h.congr_deriv
  simp only [coordinates, rotation_apply, Circle.coe_exp, perp, Complex.real_smul,
    Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_inv]
  ring_nf

/-- The actual chain rule in the manuscript's physical and normalized clocks. -/
theorem hasDerivAt_physical_coordinates {θ : ℝ → ℝ} {x c : ℝ → Plane}
    {s θ' d tin τ : ℝ} {v w : Plane} (hθ : HasDerivAt θ θ' s)
    (hx : HasDerivAt x v (tin + τ * s)) (hc : HasDerivAt c w (tin + τ * s)) :
    HasDerivAt (fun t => coordinates d (θ t) (x (tin + τ * t) - c (tin + τ * t)))
      (-θ' • perp (coordinates d (θ s) (x (tin + τ * s) - c (tin + τ * s))) +
        (τ / d) • rotation (Circle.exp (-θ s)) (v - w)) s := by
  have hclock : HasDerivAt (fun t : ℝ => tin + τ * t) τ s := by
    simpa using ((hasDerivAt_id s).const_mul τ).const_add tin
  have hjet : HasDerivAt (fun t => x (tin + τ * t) - c (tin + τ * t)) (τ • (v - w)) s := by
    convert! (hx.scomp s hclock).sub (hc.scomp s hclock) using 1
    simp only [smul_sub]
  apply (hasDerivAt_coordinates hθ hjet).congr_deriv
  rw [map_smul, smul_smul]
  congr 1
  simp only [div_eq_mul_inv]
  ring_nf

/-- Constant translation velocities cancel from actual half-separation jets. -/
theorem affine_half_separation (T : Plane →L[ℝ] Plane) (b x y : Plane) :
    (1 / 2 : ℝ) • ((b + T x) - (b + T y)) = T ((1 / 2 : ℝ) • (x - y)) := by
  rw [map_smul, map_sub]
  congr 1
  abel

/-- The transformed exterior affine gradient gains the time factor τ;
the physical length factor cancels by linearity. -/
theorem transformed_affine_gradient (T : Plane →L[ℝ] Plane) (d τ θ : ℝ)
    (hd : d ≠ 0) (y : Plane) :
    (τ / d) • rotation (Circle.exp (-θ)) (T (d • rotation (Circle.exp θ) y)) =
      τ • isometryConjugate (rotation (Circle.exp (-θ))) T y := by
  have hsym : (rotation (Circle.exp (-θ))).symm = rotation (Circle.exp θ) := by
    simp only [rotation_symm, Circle.exp_neg, inv_inv]
  rw [isometryConjugate_apply, hsym, map_smul, map_smul, smul_smul]
  congr 1
  field_simp

end EulerLean.Vortex.MovingFrame
