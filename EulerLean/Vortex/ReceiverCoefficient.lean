import EulerLean.Vortex.RemoteContraction
import EulerLean.Vortex.RotatedMoment
import EulerLean.Vortex.SignedCoefficient

/-!
# The actual contracted strain and the receiver's signed projection

Source: Proposition 2.4, (2.20),(2.23)–(2.25), original PDF pp.18–19.
`B` is defined through actual third derivatives. Its operator bound and
the signed receiver projection control moment remainders uniformly.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverCoefficient

open SignedMoment RemoteGradient KernelGradient

/-- The source B is half the actual third-derivative contraction at e₁=1. -/
def B (T : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane := thirdContraction 1 T

theorem B_eq_antiLinear (T : Plane →L[ℝ] Plane) :
    B T = antiLinear (-3 * Complex.I * star (T 1 + Complex.I * T Complex.I)) := by
  ext v
  simp [B, thirdContraction, fderiv_secondKernel (by norm_num : (1 : Plane) ≠ 0),
    Complex.real_smul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem B_sub (S T : Plane →L[ℝ] Plane) : B (S - T) = B S - B T := by
  simp only [B_eq_antiLinear, sub_apply]
  rw [← antiLinear_sub]
  congr 1
  simp only [star_add, star_sub, star_mul]
  ring

theorem B_smul (c : ℝ) (T : Plane →L[ℝ] Plane) : B (c • T) = c • B T := by
  ext v
  simp [B_eq_antiLinear, Complex.real_smul]
  ring

theorem norm_B_le (T : Plane →L[ℝ] Plane) : ‖B T‖ ≤ 6 * ‖T‖ := by
  rw [B_eq_antiLinear, norm_antiLinear]
  have h₁ : ‖T 1‖ ≤ ‖T‖ := by simpa using T.le_opNorm (1 : Plane)
  have h₂ : ‖T Complex.I‖ ≤ ‖T‖ := by simpa using T.le_opNorm Complex.I
  have h := norm_add_le (T 1) (Complex.I * T Complex.I)
  simp only [norm_mul, Complex.norm_I, one_mul] at h
  rw [norm_mul, norm_star]
  norm_num [norm_mul]
  linarith

/-- The sign in (2.24), from the expanding coordinate U=X−Y. -/
def projection (T : Plane →L[ℝ] Plane) : ℝ :=
  -2 * (Real.sqrt 2 * (T 1).re + (T Complex.I).re)

theorem projection_sub (S T : Plane →L[ℝ] Plane) :
    projection (S - T) = projection S - projection T := by
  simp only [projection, sub_apply, Complex.sub_re]
  ring

theorem abs_projection_le (T : Plane →L[ℝ] Plane) : |projection T| ≤ 6 * ‖T‖ := by
  have h₁ : |(T 1).re| ≤ ‖T‖ :=
    (Complex.abs_re_le_norm _).trans (by simpa using T.le_opNorm (1 : Plane))
  have h₂ : |(T Complex.I).re| ≤ ‖T‖ :=
    (Complex.abs_re_le_norm _).trans (by simpa using T.le_opNorm Complex.I)
  have hsqrt : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have htri := abs_add_le (Real.sqrt 2 * (T 1).re) (T Complex.I).re
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at htri
  have hmul := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg 2)
  have hmul' := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg T)
  rw [projection, abs_mul]
  norm_num
  linarith

/-- A moment error controls the actual rotated receiver forcing by one
constant independent of the receiver angle. -/
theorem forcing_difference_le (θ : ℝ) (S T : Plane →L[ℝ] Plane) :
    |projection (isometryConjugate (rotation (Circle.exp θ)) (B S)) -
      projection (isometryConjugate (rotation (Circle.exp θ)) (B T))| ≤ 36 * ‖S - T‖ := by
  rw [← projection_sub, ← isometryConjugate_sub, ← B_sub]
  exact (abs_projection_le _).trans ((mul_le_mul_of_nonneg_left
    (by simpa only [norm_isometryConjugate] using norm_B_le (S - T)) (by norm_num)).trans_eq (by ring))

end EulerLean.Vortex.ReceiverCoefficient
