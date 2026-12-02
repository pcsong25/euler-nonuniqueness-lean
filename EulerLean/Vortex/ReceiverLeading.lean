import EulerLean.Vortex.ReceiverCoefficient

/-!
# The leading receiver forcing from the actual contracted moment

Source: Proposition 2.4, (2.23)–(2.25), original PDF pp.18–19.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverCoefficient

open SignedMoment KernelGradient

theorem B_modeTensor (e : Plane) : B (modeTensor e) = antiLinear (-6 * (star e) ^ 2) := by
  rw [B_eq_antiLinear]
  congr 1
  apply Complex.ext <;>
    simp [modeTensor, tensor_apply, Complex.inner, Complex.real_smul, perp,
      Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem isometryConjugate_rotation_antiLinear (q : Circle) (c : Plane) :
    isometryConjugate (rotation q) (antiLinear c) = antiLinear ((q : Plane) ^ 2 * c) := by
  ext v
  simp only [isometryConjugate_apply, antiLinear_apply, rotation_symm,
    rotation_apply, Circle.coe_inv_eq_conj, star_mul]
  change (q : Plane) * (c * (star v * star (star (q : Plane)))) =
    (q : Plane) ^ 2 * c * star v
  rw [star_star]
  ring

theorem projection_antiLinear (c : Plane) :
    projection (antiLinear c) = -2 * (Real.sqrt 2 * c.re + c.im) := by
  simp [projection, Complex.mul_re]

/-- The exact leading term is derived from B and the actual rotations. -/
theorem projection_leading_moment (ψ s : ℝ) :
    projection (isometryConjugate (rotation (Circle.exp s))
      (B ((2 * s) • modeTensor (rotation (Circle.exp ψ) 1)))) =
        SignedCoefficient.leadingForcing ψ s := by
  rw [B_smul, B_modeTensor, isometryConjugate_smul,
    isometryConjugate_rotation_antiLinear]
  simp [projection, SignedCoefficient.leadingForcing, rotation_apply, Circle.coe_exp,
    Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.real_smul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, pow_two,
    Real.cos_sub, Real.sin_sub, Real.cos_two_mul', Real.sin_two_mul]
  ring

end EulerLean.Vortex.ReceiverCoefficient
