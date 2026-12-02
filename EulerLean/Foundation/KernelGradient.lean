import EulerLean.Vortex.FieldSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Actual kernel gradient and its exact quadratic expansion

Source: Proposition 2.4, (2.18), original PDF pp.17–18. All operators act on
the real Euclidean plane. The expansion below is an algebraic identity for
the actual Fréchet derivative, with a genuine operator-norm remainder.
It does not yet identify the quadratic contraction with the third derivative
or prove the sharper neutral-pair remainder in (2.19).
-/

noncomputable section

namespace EulerLean.KernelGradient

open ContinuousLinearMap

/-- Complex multiplication after conjugation, regarded as a real operator. -/
def antiLinear (c : Plane) : Plane →L[ℝ] Plane :=
  (lsmul ℝ ℂ c).comp Complex.conjCLE.toContinuousLinearMap

@[simp] theorem antiLinear_apply (c v : Plane) : antiLinear c v = c * star v := rfl

theorem norm_antiLinear (c : Plane) : ‖antiLinear c‖ = ‖c‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro v
    simp only [antiLinear_apply, norm_mul, norm_star, le_refl]
  · have h := (antiLinear c).le_opNorm (1 : Plane)
    simpa using h

theorem antiLinear_add (c d : Plane) : antiLinear (c + d) = antiLinear c + antiLinear d := by
  ext v
  simp only [antiLinear_apply, add_apply, add_mul]

theorem antiLinear_sub (c d : Plane) : antiLinear (c - d) = antiLinear c - antiLinear d := by
  ext v
  simp only [antiLinear_apply, sub_apply, sub_mul]

/-- Explicit gradient of the normalized physical kernel. -/
def gradient (x : Plane) : Plane →L[ℝ] Plane :=
  antiLinear (-Complex.I / (star x) ^ 2)

theorem hasFDerivAt_kernel {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt kernel (gradient x) x := by
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := x)
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) (star_ne_zero.mpr hx)).comp x hconj
  have hd := hinv.const_mul Complex.I
  convert! hd using 1
  · funext z
    simp only [kernel_eq_I_div_conj, Function.comp_def, div_eq_mul_inv]
  · ext v
    change (-Complex.I / (star x) ^ 2) * star v =
      Complex.I * (-((star x)⁻¹ * star v * (star x)⁻¹))
    simp only [div_eq_mul_inv]
    ring

theorem fderiv_kernel {x : Plane} (hx : x ≠ 0) : fderiv ℝ kernel x = gradient x :=
  (hasFDerivAt_kernel hx).fderiv

theorem norm_gradient (x : Plane) : ‖gradient x‖ = ‖x‖⁻¹ ^ 2 := by
  simp only [gradient, norm_antiLinear, norm_div, norm_neg, Complex.norm_I,
    norm_pow, norm_star, one_div, inv_pow]

/-- Exact rational remainder of the inverse-square expansion. -/
theorem inv_sq_quadratic {a b : ℂ} (ha : a ≠ 0) (hab : a - b ≠ 0) :
    1 / (a - b) ^ 2 - (1 / a ^ 2 + 2 * b / a ^ 3 + 3 * b ^ 2 / a ^ 4) =
      b ^ 3 * (4 * a - 3 * b) / (a ^ 4 * (a - b) ^ 2) := by
  field_simp
  ring

/-- The constant, linear and quadratic terms in the actual gradient at x−y. -/
def quadratic (x y : Plane) : Plane →L[ℝ] Plane :=
  antiLinear (-Complex.I *
    (1 / (star x) ^ 2 + 2 * star y / (star x) ^ 3 + 3 * (star y) ^ 2 / (star x) ^ 4))

theorem gradient_sub_quadratic {x y : Plane} (hx : x ≠ 0) (hxy : x - y ≠ 0) :
    gradient (x - y) - quadratic x y =
      antiLinear (-Complex.I * ((star y) ^ 3 * (4 * star x - 3 * star y) /
        ((star x) ^ 4 * (star x - star y) ^ 2))) := by
  rw [gradient, quadratic, ← antiLinear_sub]
  congr 1
  rw [star_sub]
  have h := inv_sq_quadratic (star_ne_zero.mpr hx)
    (show star x - star y ≠ 0 by simpa only [← star_sub] using star_ne_zero.mpr hxy)
  linear_combination -Complex.I * h

/-- Uniform quadratic Taylor remainder on the genuine half-distance ball.
This is a bound for the actual real derivative of K, not a formal matrix. -/
theorem norm_gradient_sub_quadratic_le {x y : Plane} {D : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (hy : ‖y‖ ≤ D / 2) :
    ‖fderiv ℝ kernel (x - y) - quadratic x y‖ ≤ 24 * ‖y‖ ^ 3 / D ^ 5 := by
  have hlower : D / 2 ≤ ‖x - y‖ := by
    have h := norm_sub_norm_le x y
    rw [hx] at h
    linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx ▸ hD)
  have hxy0 : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hlower)
  rw [fderiv_kernel hxy0, gradient_sub_quadratic hx0 hxy0, norm_antiLinear]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    norm_pow, norm_star]
  have hnum : ‖4 * star x - 3 * star y‖ ≤ 6 * D := by
    have h := norm_sub_le (4 * star x) (3 * star y)
    norm_num [norm_mul, norm_star] at h
    rw [hx] at h
    change ‖4 * star x - 3 * star y‖ ≤ 4 * D + 3 * ‖y‖ at h
    linarith
  have hdenom : D ^ 4 * (D / 2) ^ 2 ≤ ‖x‖ ^ 4 * ‖star x - star y‖ ^ 2 := by
    rw [hx, ← star_sub, norm_star]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hlower 2) (by positivity)
  have hsmallpos : 0 < D ^ 4 * (D / 2) ^ 2 := by positivity
  calc
    _ ≤ (‖y‖ ^ 3 * (6 * D)) / (D ^ 4 * (D / 2) ^ 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
        hsmallpos hdenom
    _ = 24 * ‖y‖ ^ 3 / D ^ 5 := by field_simp; ring

end EulerLean.KernelGradient
