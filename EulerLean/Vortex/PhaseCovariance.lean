import EulerLean.Vortex.RemoteScaling

/-!
# Rotation covariance of the complete contracted moment

Source: Proposition 2.4, proof p.19. These identities use the complete
actual moment operator, so its bounded remainder transforms together with
its leading mode.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverCoefficient

open SignedMoment RemoteGradient KernelGradient

/-- Actual real plane operators split into complex-linear and anti-linear parts. -/
theorem operator_complex_decomposition (T : Plane →L[ℝ] Plane) (z : Plane) :
    T z = ((T 1 - Complex.I * T Complex.I) / 2) * z +
      ((T 1 + Complex.I * T Complex.I) / 2) * star z := by
  have hz : z = z.re • (1 : Plane) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hT : T z = z.re • T 1 + z.im • T Complex.I := by
    calc
      _ = T (z.re • (1 : Plane) + z.im • Complex.I) := congrArg T hz
      _ = _ := by rw [map_add, map_smul, map_smul]
  rw [hT]
  apply Complex.ext <;>
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- B reverses the rotation angle of the full real tensor. -/
theorem B_isometryConjugate_rotation (q : Circle) (T : Plane →L[ℝ] Plane) :
    B (isometryConjugate (rotation q) T) =
      isometryConjugate (rotation q⁻¹) (B T) := by
  rw [B_eq_antiLinear, B_eq_antiLinear, isometryConjugate_rotation_antiLinear]
  congr 1
  simp only [isometryConjugate_apply, rotation_symm, rotation_apply, Circle.coe_inv_eq_conj]
  erw [operator_complex_decomposition T (star (q : Plane) * 1),
    operator_complex_decomposition T (star (q : Plane) * Complex.I)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- Explicit coefficient of the genuine contraction at every nonzero point. -/
theorem thirdContraction_eq_antiLinear {x : Plane} (hx : x ≠ 0) (T : Plane →L[ℝ] Plane) :
    thirdContraction x T =
      antiLinear ((star x)⁻¹ ^ 4 * (-3 * Complex.I * star (T 1 + Complex.I * T Complex.I))) := by
  ext v
  simp only [thirdContraction, fderiv_secondKernel hx, antiLinear_apply,
    add_apply, smul_apply, Complex.real_smul]
  simp only [div_eq_mul_inv, inv_pow, star_one, Complex.star_def,
    Complex.conj_I]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem isometryConjugate_rotation_mul (q p : Circle) (T : Plane →L[ℝ] Plane) :
    isometryConjugate (rotation q) (isometryConjugate (rotation p) T) =
      isometryConjugate (rotation (q * p)) T := by
  ext v
  simp only [isometryConjugate_apply, rotation_symm, rotation_apply,
    Circle.coe_mul, Circle.coe_inv, mul_inv_rev]
  simp only [mul_assoc]

/-- Rotation covariance of the true remote contraction, including all
entries of the complete moment. -/
theorem thirdContraction_rotated_point (q : Circle) {x : Plane} (hx : x ≠ 0)
    (T : Plane →L[ℝ] Plane) :
    thirdContraction (rotation q x) T = isometryConjugate (rotation q)
      (thirdContraction x (isometryConjugate (rotation q⁻¹) T)) := by
  have hqx : rotation q x ≠ 0 := by
    intro h
    exact hx ((rotation q).injective (by simpa only [map_zero] using h))
  have hc := congrArg (fun L : Plane →L[ℝ] Plane => L 1)
    (B_isometryConjugate_rotation q⁻¹ T)
  simp only [B_eq_antiLinear, isometryConjugate_rotation_antiLinear, inv_inv,
    antiLinear_apply, star_one, mul_one] at hc
  have hqconj : (q : Plane)⁻¹ = star (q : Plane) := Circle.coe_inv_eq_conj q
  have hinv : (star (q : Plane))⁻¹ = (q : Plane) := by rw [← hqconj, inv_inv]
  rw [thirdContraction_eq_antiLinear hqx, thirdContraction_eq_antiLinear hx,
    isometryConjugate_rotation_antiLinear, hc]
  congr 1
  simp only [rotation_apply, star_mul, mul_inv_rev, hinv]
  ring

theorem isometryConjugate_rotation_add (α β : ℝ) (T : Plane →L[ℝ] Plane) :
    isometryConjugate (rotation (Circle.exp α))
      (isometryConjugate (rotation (Circle.exp β)) T) =
        isometryConjugate (rotation (Circle.exp (α + β))) T := by
  rw [isometryConjugate_rotation_mul, Circle.exp_add]

theorem B_isometryConjugate_angle (θ : ℝ) (T : Plane →L[ℝ] Plane) :
    B (isometryConjugate (rotation (Circle.exp θ)) T) =
      isometryConjugate (rotation (Circle.exp (-θ))) (B T) := by
  rw [B_isometryConjugate_rotation, Circle.exp_neg]

/-- The complete remote moment, viewed in the receiver's initial coordinates,
has precisely the source effective phase θ+θrec−2θline. This transforms its
actual remainder as well as its leading mode. -/
theorem remote_receiver_phase (D θ θrec θline : ℝ) (hD : D ≠ 0)
    (T : Plane →L[ℝ] Plane) :
    isometryConjugate (rotation (Circle.exp (-θrec)))
      (thirdContraction (rotation (Circle.exp θline) (D : Plane))
        (isometryConjugate (rotation (Circle.exp θ)) T)) =
      (D ^ 4)⁻¹ • B
        (isometryConjugate (rotation (Circle.exp (θ + θrec - 2 * θline))) T) := by
  have hx : (D : Plane) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  rw [thirdContraction_rotated_point _ hx, ← Circle.exp_neg,
    isometryConjugate_rotation_add, thirdContraction_real_distance D hD]
  simp only [B_isometryConjugate_angle, isometryConjugate_smul,
    isometryConjugate_rotation_add]
  have hangle : -θrec + θline + -(-θline + θ) = -(θ + θrec - 2 * θline) := by ring
  rw [hangle]

end EulerLean.Vortex.ReceiverCoefficient
