import EulerLean.Foundation.KernelThirdDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiated Taylor remainder and neutral-pair cancellation

Source: Proposition 2.4, (2.19), PDF pp.17–18. The coefficient below is
exactly the remainder of the actual real kernel gradient. Its derivative
and the mean-value bound are proved on the genuine half-distance ball.
Only the pair endpoints need satisfy the source-size condition.
-/

noncomputable section

namespace EulerLean.KernelGradient

open Set

/-- Scalar coefficient of the cubic remainder of the inverse-square kernel. -/
def scalarTaylorRemainder (a b : Plane) : Plane :=
  -Complex.I * (1 / (a - b) ^ 2 - 1 / a ^ 2 - 2 * b / a ^ 3 - 3 * b ^ 2 / a ^ 4)

def scalarTaylorRemainderDerivative (a b : Plane) : Plane :=
  -2 * Complex.I * b ^ 2 * (6 * a ^ 2 - 8 * a * b + 3 * b ^ 2) /
    (a ^ 4 * (a - b) ^ 3)

def taylorRemainderCoefficient (x y : Plane) : Plane :=
  scalarTaylorRemainder (star x) (star y)

/-- The exact complex derivative exposes two powers of the displaced point. -/
theorem hasDerivAt_scalarTaylorRemainder {a b : Plane}
    (ha : a ≠ 0) (hab : a - b ≠ 0) :
    HasDerivAt (scalarTaylorRemainder a) (scalarTaylorRemainderDerivative a b) b := by
  have hfirst := (hasDerivAt_const_div_sq (1 : Plane) hab).comp b
    ((hasDerivAt_const b a).sub (hasDerivAt_id b))
  have hlinear := ((hasDerivAt_id b).const_mul (2 : Plane)).div_const (a ^ 3)
  have hquad := (((hasDerivAt_id b).pow 2).const_mul (3 : Plane)).div_const (a ^ 4)
  have h := (((hfirst.sub_const (1 / a ^ 2)).sub hlinear).sub hquad).const_mul (-Complex.I)
  convert! h using 1
  simp only [scalarTaylorRemainderDerivative]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, id_eq, pow_one, one_mul, mul_one, zero_sub]
  field_simp
  ring

theorem hasFDerivAt_taylorRemainderCoefficient {x y : Plane}
    (hx : x ≠ 0) (hxy : x - y ≠ 0) :
    HasFDerivAt (taylorRemainderCoefficient x)
      (antiLinear (scalarTaylorRemainderDerivative (star x) (star y))) y := by
  exact hasFDerivAt_conj_comp (hasDerivAt_scalarTaylorRemainder (star_ne_zero.mpr hx)
    (by simpa only [← star_sub] using star_ne_zero.mpr hxy))

/-- This coefficient is the actual operator-valued gradient remainder. -/
theorem gradient_remainder_eq_coefficient (x y : Plane) :
    gradient (x - y) - quadratic x y = antiLinear (taylorRemainderCoefficient x y) := by
  rw [gradient, quadratic, ← antiLinear_sub]
  congr 1
  simp only [taylorRemainderCoefficient, scalarTaylorRemainder, star_sub]
  ring

theorem actual_gradient_remainder_eq_coefficient {x y : Plane} (hxy : x - y ≠ 0) :
    fderiv ℝ kernel (x - y) - quadratic x y = antiLinear (taylorRemainderCoefficient x y) := by
  rw [fderiv_kernel hxy, gradient_remainder_eq_coefficient]

/-- A half-distance displacement cannot encounter the kernel pole. -/
theorem half_distance_sub_ne_zero {x y : Plane} {D : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (hy : ‖y‖ ≤ D / 2) : x - y ≠ 0 := by
  have h := norm_sub_norm_le x y
  rw [hx] at h
  exact norm_pos_iff.mp (by linarith)

/-- The derivative of the genuine remainder has the source's quadratic
size and fifth inverse-distance power, uniformly on the half-distance ball. -/
theorem norm_fderiv_taylorRemainderCoefficient_le {x y : Plane} {D : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (hy : ‖y‖ ≤ D / 2) :
    ‖fderiv ℝ (taylorRemainderCoefficient x) y‖ ≤ 192 * ‖y‖ ^ 2 / D ^ 5 := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx ▸ hD)
  have hxy := half_distance_sub_ne_zero hD hx hy
  have hlower : D / 2 ≤ ‖x - y‖ := by
    have h := norm_sub_norm_le x y
    rw [hx] at h
    linarith
  rw [(hasFDerivAt_taylorRemainderCoefficient hx0 hxy).fderiv, norm_antiLinear]
  simp only [scalarTaylorRemainderDerivative, norm_div, norm_mul, norm_pow, norm_neg,
    Complex.norm_I, norm_star, mul_one]
  norm_num only [Complex.norm_ofNat]
  have hpoly : ‖6 * (star x) ^ 2 - 8 * star x * star y + 3 * (star y) ^ 2‖ ≤ 12 * D ^ 2 := by
    have h₁ := norm_add_le (6 * (star x) ^ 2 - 8 * star x * star y) (3 * (star y) ^ 2)
    have h₂ := norm_sub_le (6 * (star x) ^ 2) (8 * star x * star y)
    norm_num [norm_mul, norm_pow, norm_star, hx] at h₁ h₂
    apply (h₁.trans (add_le_add h₂ (le_refl (3 * ‖y‖ ^ 2)))).trans
    nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy 2,
      mul_le_mul_of_nonneg_left hy hD.le]
  have hdenom : D ^ 4 * (D / 2) ^ 3 ≤ ‖x‖ ^ 4 * ‖star x - star y‖ ^ 3 := by
    rw [hx, ← star_sub, norm_star]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hlower 3) (by positivity)
  calc
    _ ≤ (2 * ‖y‖ ^ 2 * (12 * D ^ 2)) / (D ^ 4 * (D / 2) ^ 3) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpoly (by positivity))
        (by positivity) hdenom
    _ = 192 * ‖y‖ ^ 2 / D ^ 5 := by field_simp; ring

/-- The intersection of two convex balls controls distance from the pole
and the pair's own size simultaneously; no bound on H relative to D is assumed. -/
theorem norm_taylorRemainderCoefficient_sub_le {x p q : Plane} {D H : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D)
    (hp : ‖p‖ ≤ D / 2) (hq : ‖q‖ ≤ D / 2)
    (hpH : ‖p‖ ≤ H) (hqH : ‖q‖ ≤ H) :
    ‖taylorRemainderCoefficient x p - taylorRemainderCoefficient x q‖ ≤
      (192 * H ^ 2 / D ^ 5) * ‖p - q‖ := by
  let S := Metric.closedBall (0 : Plane) (D / 2) ∩ Metric.closedBall (0 : Plane) H
  have hS : Convex ℝ S := (convex_closedBall (0 : Plane) (D / 2)).inter (convex_closedBall 0 H)
  have hmem (z : Plane) : z ∈ S ↔ ‖z‖ ≤ D / 2 ∧ ‖z‖ ≤ H := by
    simp only [S, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  have hdiff (z : Plane) (hz : z ∈ S) : DifferentiableAt ℝ (taylorRemainderCoefficient x) z :=
    (hasFDerivAt_taylorRemainderCoefficient (norm_pos_iff.mp (hx ▸ hD))
      (half_distance_sub_ne_zero hD hx (hmem z |>.mp hz).1)).differentiableAt
  have hbound (z : Plane) (hz : z ∈ S) :
      ‖fderiv ℝ (taylorRemainderCoefficient x) z‖ ≤ 192 * H ^ 2 / D ^ 5 := by
    obtain ⟨hzD, hzH⟩ := (hmem z).mp hz
    apply (norm_fderiv_taylorRemainderCoefficient_le hD hx hzD).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) hzH 2) (by norm_num)) (by positivity)
  exact hS.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    ((hmem q).mpr ⟨hq, hqH⟩) ((hmem p).mpr ⟨hp, hpH⟩)

/-- Subtracting the actual gradient remainders across one neutral pair
gains its vector length. Only the two endpoints satisfy the size hypothesis. -/
theorem norm_gradient_remainder_pair_le {x m d : Plane} {D : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D)
    (hp : ‖m + d / 2‖ ≤ D / 2) (hm : ‖m - d / 2‖ ≤ D / 2) :
    ‖(fderiv ℝ kernel (x - (m + d / 2)) - quadratic x (m + d / 2)) -
        (fderiv ℝ kernel (x - (m - d / 2)) - quadratic x (m - d / 2))‖ ≤
      192 * ‖d‖ * (‖m‖ + ‖d‖) ^ 2 / D ^ 5 := by
  have hnorm : ‖d / (2 : ℂ)‖ = ‖d‖ / 2 := by rw [norm_div]; norm_num
  have hpH : ‖m + d / 2‖ ≤ ‖m‖ + ‖d‖ / 2 := by
    simpa only [hnorm] using norm_add_le m (d / 2)
  have hmH : ‖m - d / 2‖ ≤ ‖m‖ + ‖d‖ / 2 := by
    simpa only [hnorm] using norm_sub_le m (d / 2)
  rw [actual_gradient_remainder_eq_coefficient (half_distance_sub_ne_zero hD hx hp),
    actual_gradient_remainder_eq_coefficient (half_distance_sub_ne_zero hD hx hm),
    ← antiLinear_sub, norm_antiLinear]
  have h := norm_taylorRemainderCoefficient_sub_le hD hx hp hm hpH hmH
  have hdiff : m + d / 2 - (m - d / 2) = d := by ring
  rw [hdiff] at h
  apply h.trans
  have hsq : (‖m‖ + ‖d‖ / 2) ^ 2 ≤ (‖m‖ + ‖d‖) ^ 2 := by
    nlinarith [norm_nonneg m, norm_nonneg d]
  calc
    _ = 192 * ‖d‖ * (‖m‖ + ‖d‖ / 2) ^ 2 / D ^ 5 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)

end EulerLean.KernelGradient
