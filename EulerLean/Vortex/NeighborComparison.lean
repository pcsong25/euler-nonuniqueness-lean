import EulerLean.Vortex.NeighborScattering
import Mathlib.Tactic.GCongr

/-!
# Spatial comparison preserving neutral-pair cancellation

Source: Proposition 2.2, PDF pp.15–16. The pair-vector and midpoint-correction
comparisons use exact kernel identities and endpoint separation. The extra
inverse power in the midpoint-difference variable is retained.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace EulerLean.Vortex.NeighborComparison

open ConfigurationField GeneralPairs

def secondDifference (Q a : Plane) : Plane := kernel (Q + a) - 2 * kernel Q + kernel (Q - a)
def symmetricDifference (Q a : Plane) : Plane := kernel (Q + a) - kernel (Q - a)

theorem norm_mul_difference (a b c d : Plane) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  have heq : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [heq]
  simpa only [norm_mul] using norm_add_le ((a - c) * b) (c * (b - d))

theorem product_two_norm {a b : Plane} {A : ℝ} (hA : 0 ≤ A) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
    ‖a * b‖ ≤ A ^ 2 := by
  rw [norm_mul, pow_two]
  exact mul_le_mul ha hb (norm_nonneg _) hA

theorem product_three_norm {a b c : Plane} {A : ℝ} (hA : 0 ≤ A)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ A) : ‖a * b * c‖ ≤ A ^ 3 := by
  rw [norm_mul]
  have h := mul_le_mul (product_two_norm hA ha hb) hc (norm_nonneg _) (sq_nonneg A)
  simpa only [show A ^ 2 * A = A ^ 3 by ring] using h

theorem product_two_difference {a b c d : Plane} {A : ℝ}
    (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ A) :
    ‖a * b - c * d‖ ≤ A * (‖a - c‖ + ‖b - d‖) := by
  calc
    _ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := norm_mul_difference _ _ _ _
    _ ≤ ‖a - c‖ * A + A * ‖b - d‖ := by gcongr
    _ = A * (‖a - c‖ + ‖b - d‖) := by ring

theorem product_three_difference {a b c a' b' c' : Plane} {A : ℝ} (hA : 0 ≤ A)
    (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ A) (ha' : ‖a'‖ ≤ A) (hb' : ‖b'‖ ≤ A) :
    ‖a * b * c - a' * b' * c'‖ ≤ A ^ 2 * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖) := by
  calc
    _ ≤ ‖a * b - a' * b'‖ * ‖c‖ + ‖a' * b'‖ * ‖c - c'‖ := norm_mul_difference _ _ _ _
    _ ≤ (A * (‖a - a'‖ + ‖b - b'‖)) * A + A ^ 2 * ‖c - c'‖ := by
      gcongr
      · exact product_two_difference hb ha'
      · exact product_two_norm hA ha' hb'
    _ = A ^ 2 * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖) := by ring

/-- Exact three-kernel formula displaying both neutral cancellations. -/
theorem secondDifference_product {Q a : Plane} (hQ : Q ≠ 0) (hp : Q + a ≠ 0) (hm : Q - a ≠ 0) :
    secondDifference Q a = (-2 * (star a) ^ 2) * (kernel Q * kernel (Q + a) * kernel (Q - a)) := by
  rw [secondDifference, kernel_second_difference_eq hQ hp hm]
  simp only [kernel_eq_I_div_conj]
  have hQ' := star_ne_zero.mpr hQ
  have hp' := star_ne_zero.mpr hp
  have hm' := star_ne_zero.mpr hm
  field_simp
  simp only [Complex.I_sq]
  ring

/-- Exact two-kernel formula displaying the midpoint's first cancellation. -/
theorem symmetricDifference_product {Q a : Plane} (hp : Q + a ≠ 0) (hm : Q - a ≠ 0) :
    symmetricDifference Q a = (2 * Complex.I * star a) * (kernel (Q + a) * kernel (Q - a)) := by
  simp only [symmetricDifference, kernel_eq_I_div_conj]
  have hp' := star_ne_zero.mpr hp
  have hm' := star_ne_zero.mpr hm
  have heq : star (Q + a) - star (Q - a) = 2 * star a := by
    simp only [star_add, star_sub]
    ring
  field_simp
  simp only [Complex.I_sq]
  linear_combination -heq

theorem kernel_norm_le {r : ℝ} {z : Plane} (hr : 0 < r) (hz : r ≤ ‖z‖) :
    ‖kernel z‖ ≤ 1 / r := by
  rw [norm_kernel]
  simpa only [one_div] using one_div_le_one_div_of_le hr hz

theorem shifted_difference_bounds (Q a Q' a' : Plane) :
    ‖(Q + a) - (Q' + a')‖ ≤ ‖Q - Q'‖ + ‖a - a'‖ ∧
      ‖(Q - a) - (Q' - a')‖ ≤ ‖Q - Q'‖ + ‖a - a'‖ := by
  have hp : (Q + a) - (Q' + a') = (Q - Q') + (a - a') := by ring
  have hm : (Q - a) - (Q' - a') = (Q - Q') - (a - a') := by ring
  exact ⟨by rw [hp]; exact norm_add_le _ _, by rw [hm]; exact norm_sub_le _ _⟩

/-- The product of the three reciprocal kernel factors retains the fourth
inverse power when its center changes. -/
theorem kernel_product_three_difference {Q a Q' a' : Plane} {r : ℝ} (hr : 0 < r)
    (hQ : r ≤ ‖Q‖) (hp : r ≤ ‖Q + a‖) (hm : r ≤ ‖Q - a‖)
    (hQ' : r ≤ ‖Q'‖) (hp' : r ≤ ‖Q' + a'‖) (hm' : r ≤ ‖Q' - a'‖) :
    ‖kernel Q * kernel (Q + a) * kernel (Q - a) -
        kernel Q' * kernel (Q' + a') * kernel (Q' - a')‖ ≤
      (3 * ‖Q - Q'‖ + 2 * ‖a - a'‖) / r ^ 4 := by
  have hA : 0 ≤ 1 / r := by positivity
  have hd₀ := norm_kernel_sub_le hr hQ hQ'
  have hdp := (norm_kernel_sub_le hr hp hp').trans
    (div_le_div_of_nonneg_right (shifted_difference_bounds Q a Q' a').1 (sq_nonneg r))
  have hdm := (norm_kernel_sub_le hr hm hm').trans
    (div_le_div_of_nonneg_right (shifted_difference_bounds Q a Q' a').2 (sq_nonneg r))
  calc
    _ ≤ (1 / r) ^ 2 * (‖kernel Q - kernel Q'‖ +
          ‖kernel (Q + a) - kernel (Q' + a')‖ + ‖kernel (Q - a) - kernel (Q' - a')‖) :=
      product_three_difference hA (kernel_norm_le hr hp) (kernel_norm_le hr hm)
        (kernel_norm_le hr hQ') (kernel_norm_le hr hp')
    _ ≤ (1 / r) ^ 2 * (‖Q - Q'‖ / r ^ 2 +
          (‖Q - Q'‖ + ‖a - a'‖) / r ^ 2 + (‖Q - Q'‖ + ‖a - a'‖) / r ^ 2) := by gcongr
    _ = (3 * ‖Q - Q'‖ + 2 * ‖a - a'‖) / r ^ 4 := by field_simp; ring

theorem kernel_product_two_difference {Q a Q' a' : Plane} {r : ℝ} (hr : 0 < r)
    (hp : r ≤ ‖Q + a‖) (hm : r ≤ ‖Q - a‖)
    (hp' : r ≤ ‖Q' + a'‖) (hm' : r ≤ ‖Q' - a'‖) :
    ‖kernel (Q + a) * kernel (Q - a) - kernel (Q' + a') * kernel (Q' - a')‖ ≤
      (2 * ‖Q - Q'‖ + 2 * ‖a - a'‖) / r ^ 3 := by
  have hdp := (norm_kernel_sub_le hr hp hp').trans
    (div_le_div_of_nonneg_right (shifted_difference_bounds Q a Q' a').1 (sq_nonneg r))
  have hdm := (norm_kernel_sub_le hr hm hm').trans
    (div_le_div_of_nonneg_right (shifted_difference_bounds Q a Q' a').2 (sq_nonneg r))
  calc
    _ ≤ (1 / r) * (‖kernel (Q + a) - kernel (Q' + a')‖ +
          ‖kernel (Q - a) - kernel (Q' - a')‖) :=
      product_two_difference (kernel_norm_le hr hm) (kernel_norm_le hr hp')
    _ ≤ (1 / r) * ((‖Q - Q'‖ + ‖a - a'‖) / r ^ 2 +
          (‖Q - Q'‖ + ‖a - a'‖) / r ^ 2) := by gcongr
    _ = (2 * ‖Q - Q'‖ + 2 * ‖a - a'‖) / r ^ 3 := by field_simp; ring

/-- Comparing the exact second differences preserves cubic sensitivity to
the pair vector and quartic sensitivity to the midpoint separation. -/
theorem secondDifference_comparison {Q a Q' a' : Plane} {r : ℝ} (hr : 1 ≤ r)
    (ha : ‖a‖ ≤ 2) (ha' : ‖a'‖ ≤ 2)
    (hQ : r ≤ ‖Q‖) (hp : r ≤ ‖Q + a‖) (hm : r ≤ ‖Q - a‖)
    (hQ' : r ≤ ‖Q'‖) (hp' : r ≤ ‖Q' + a'‖) (hm' : r ≤ ‖Q' - a'‖) :
    ‖secondDifference Q a - secondDifference Q' a'‖ ≤
      24 * ‖a - a'‖ / r ^ 3 + 24 * ‖Q - Q'‖ / r ^ 4 := by
  have hrpos : 0 < r := by linarith
  have hA : 0 ≤ 1 / r := by positivity
  have hn : ‖(-2 : ℂ) * (star a') ^ 2‖ ≤ 8 := by
    rw [norm_mul, norm_pow, norm_star]
    norm_num only [norm_neg, Complex.norm_ofNat]
    nlinarith [norm_nonneg a']
  have hne : (-2 : ℂ) * (star a) ^ 2 - (-2 : ℂ) * (star a') ^ 2 =
      (-2 : ℂ) * star (a - a') * star (a + a') := by
    simp only [star_sub, star_add]
    ring
  have hnd : ‖(-2 : ℂ) * (star a) ^ 2 - (-2 : ℂ) * (star a') ^ 2‖ ≤ 8 * ‖a - a'‖ := by
    rw [hne, norm_mul, norm_mul, norm_star, norm_star]
    norm_num only [norm_neg, Complex.norm_ofNat]
    have hs : ‖a + a'‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
    calc
      2 * ‖a - a'‖ * ‖a + a'‖ ≤ 2 * ‖a - a'‖ * 4 := by gcongr
      _ = 8 * ‖a - a'‖ := by ring
  have hPn := product_three_norm hA (kernel_norm_le hrpos hQ)
    (kernel_norm_le hrpos hp) (kernel_norm_le hrpos hm)
  have hPd := kernel_product_three_difference hrpos hQ hp hm hQ' hp' hm'
  have hpow : r ^ 3 ≤ r ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hr (pow_nonneg hrpos.le 3)
    nlinarith
  rw [secondDifference_product (norm_pos_iff.mp (hrpos.trans_le hQ))
    (norm_pos_iff.mp (hrpos.trans_le hp)) (norm_pos_iff.mp (hrpos.trans_le hm)),
    secondDifference_product (norm_pos_iff.mp (hrpos.trans_le hQ'))
    (norm_pos_iff.mp (hrpos.trans_le hp')) (norm_pos_iff.mp (hrpos.trans_le hm'))]
  calc
    _ ≤ ‖(-2 : ℂ) * (star a) ^ 2 - (-2 : ℂ) * (star a') ^ 2‖ *
          ‖kernel Q * kernel (Q + a) * kernel (Q - a)‖ +
        ‖(-2 : ℂ) * (star a') ^ 2‖ *
          ‖kernel Q * kernel (Q + a) * kernel (Q - a) -
            kernel Q' * kernel (Q' + a') * kernel (Q' - a')‖ := norm_mul_difference _ _ _ _
    _ ≤ (8 * ‖a - a'‖) * (1 / r) ^ 3 +
          8 * ((3 * ‖Q - Q'‖ + 2 * ‖a - a'‖) / r ^ 4) := by gcongr
    _ = 8 * ‖a - a'‖ / r ^ 3 + 16 * ‖a - a'‖ / r ^ 4 +
          24 * ‖Q - Q'‖ / r ^ 4 := by field_simp; ring
    _ ≤ 8 * ‖a - a'‖ / r ^ 3 + 16 * ‖a - a'‖ / r ^ 3 +
          24 * ‖Q - Q'‖ / r ^ 4 := by
      gcongr
    _ = 24 * ‖a - a'‖ / r ^ 3 + 24 * ‖Q - Q'‖ / r ^ 4 := by ring

/-- Comparing first differences retains quadratic vector sensitivity and
cubic midpoint sensitivity. -/
theorem symmetricDifference_comparison {Q a Q' a' : Plane} {r : ℝ} (hr : 1 ≤ r)
    (ha' : ‖a'‖ ≤ 2) (hp : r ≤ ‖Q + a‖) (hm : r ≤ ‖Q - a‖)
    (hp' : r ≤ ‖Q' + a'‖) (hm' : r ≤ ‖Q' - a'‖) :
    ‖symmetricDifference Q a - symmetricDifference Q' a'‖ ≤
      10 * ‖a - a'‖ / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3 := by
  have hrpos : 0 < r := by linarith
  have hA : 0 ≤ 1 / r := by positivity
  have hn : ‖(2 * Complex.I * star a')‖ ≤ 4 := by
    simp only [norm_mul, norm_star, Complex.norm_I, mul_one]
    norm_num only [Complex.norm_ofNat]
    linarith
  have hnd : ‖2 * Complex.I * star a - 2 * Complex.I * star a'‖ = 2 * ‖a - a'‖ := by
    rw [← mul_sub, ← star_sub]
    simp only [norm_mul, norm_star, Complex.norm_I, mul_one]
    norm_num
  have hPn := product_two_norm hA (kernel_norm_le hrpos hp) (kernel_norm_le hrpos hm)
  have hPd := kernel_product_two_difference hrpos hp hm hp' hm'
  have hpow : r ^ 2 ≤ r ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
    nlinarith
  rw [symmetricDifference_product (norm_pos_iff.mp (hrpos.trans_le hp))
    (norm_pos_iff.mp (hrpos.trans_le hm)),
    symmetricDifference_product (norm_pos_iff.mp (hrpos.trans_le hp'))
    (norm_pos_iff.mp (hrpos.trans_le hm'))]
  calc
    _ ≤ ‖2 * Complex.I * star a - 2 * Complex.I * star a'‖ *
          ‖kernel (Q + a) * kernel (Q - a)‖ +
        ‖2 * Complex.I * star a'‖ *
          ‖kernel (Q + a) * kernel (Q - a) - kernel (Q' + a') * kernel (Q' - a')‖ :=
      norm_mul_difference _ _ _ _
    _ ≤ (2 * ‖a - a'‖) * (1 / r) ^ 2 +
          4 * ((2 * ‖Q - Q'‖ + 2 * ‖a - a'‖) / r ^ 3) := by rw [hnd]; gcongr
    _ = 2 * ‖a - a'‖ / r ^ 2 + 8 * ‖a - a'‖ / r ^ 3 +
          8 * ‖Q - Q'‖ / r ^ 3 := by field_simp; ring
    _ ≤ 2 * ‖a - a'‖ / r ^ 2 + 8 * ‖a - a'‖ / r ^ 2 +
          8 * ‖Q - Q'‖ / r ^ 3 := by gcongr
    _ = 10 * ‖a - a'‖ / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3 := by ring

/-- Separation of the center and all four actual companion arguments. -/
def Separated (r : ℝ) (Q d f : Plane) : Prop :=
  r ≤ ‖Q‖ ∧ r ≤ ‖Q + (d - f) / 2‖ ∧ r ≤ ‖Q - (d - f) / 2‖ ∧
    r ≤ ‖Q + (d + f) / 2‖ ∧ r ≤ ‖Q - (d + f) / 2‖

theorem half_sum_norms {d f : Plane} (hd : ‖d‖ ≤ 2) (hf : ‖f‖ ≤ 2) :
    ‖(d - f) / 2‖ ≤ 2 ∧ ‖(d + f) / 2‖ ≤ 2 := by
  constructor
  · rw [norm_div]
    norm_num
    linarith [norm_sub_le d f]
  · rw [norm_div]
    norm_num
    linarith [norm_add_le d f]

theorem half_sum_differences (d f d' f' : Plane) :
    ‖(d - f) / 2 - (d' - f') / 2‖ ≤ (‖d - d'‖ + ‖f - f'‖) / 2 ∧
      ‖(d + f) / 2 - (d' + f') / 2‖ ≤ (‖d - d'‖ + ‖f - f'‖) / 2 := by
  have heq₁ : (d - f) / 2 - (d' - f') / 2 = ((d - d') - (f - f')) / 2 := by ring
  have heq₂ : (d + f) / 2 - (d' + f') / 2 = ((d - d') + (f - f')) / 2 := by ring
  constructor
  · rw [heq₁, norm_div]
    norm_num
    linarith [norm_sub_le (d - d') (f - f')]
  · rw [heq₂, norm_div]
    norm_num
    linarith [norm_add_le (d - d') (f - f')]

/-- The full neutral vector field retains cubic vector sensitivity and
quartic midpoint sensitivity in a genuine two-configuration comparison. -/
theorem vectorRate_comparison {Q d f Q' d' f' : Plane} {r : ℝ} (hr : 1 ≤ r)
    (hd : ‖d‖ ≤ 2) (hf : ‖f‖ ≤ 2) (hd' : ‖d'‖ ≤ 2) (hf' : ‖f'‖ ≤ 2)
    (hs : Separated r Q d f) (hs' : Separated r Q' d' f') :
    ‖vectorRate Q d f - vectorRate Q' d' f'‖ ≤
      24 * (‖d - d'‖ + ‖f - f'‖) / r ^ 3 + 48 * ‖Q - Q'‖ / r ^ 4 := by
  have hn := half_sum_norms hd hf
  have hn' := half_sum_norms hd' hf'
  have hdiff := half_sum_differences d f d' f'
  have ha := secondDifference_comparison hr hn.1 hn'.1 hs.1 hs.2.1 hs.2.2.1
    hs'.1 hs'.2.1 hs'.2.2.1
  have hb := secondDifference_comparison hr hn.2 hn'.2 hs.1 hs.2.2.2.1 hs.2.2.2.2
    hs'.1 hs'.2.2.2.1 hs'.2.2.2.2
  have heq : vectorRate Q d f - vectorRate Q' d' f' =
      (secondDifference Q ((d - f) / 2) - secondDifference Q' ((d' - f') / 2)) -
      (secondDifference Q ((d + f) / 2) - secondDifference Q' ((d' + f') / 2)) := by
    unfold vectorRate secondDifference
    abel
  rw [heq]
  calc
    _ ≤ ‖secondDifference Q ((d - f) / 2) - secondDifference Q' ((d' - f') / 2)‖ +
        ‖secondDifference Q ((d + f) / 2) - secondDifference Q' ((d' + f') / 2)‖ := norm_sub_le _ _
    _ ≤ (24 * ‖(d - f) / 2 - (d' - f') / 2‖ / r ^ 3 + 24 * ‖Q - Q'‖ / r ^ 4) +
        (24 * ‖(d + f) / 2 - (d' + f') / 2‖ / r ^ 3 + 24 * ‖Q - Q'‖ / r ^ 4) := add_le_add ha hb
    _ ≤ (24 * ((‖d - d'‖ + ‖f - f'‖) / 2) / r ^ 3 + 24 * ‖Q - Q'‖ / r ^ 4) +
        (24 * ((‖d - d'‖ + ‖f - f'‖) / 2) / r ^ 3 + 24 * ‖Q - Q'‖ / r ^ 4) := by
      gcongr
      · exact hdiff.1
      · exact hdiff.2
    _ = 24 * (‖d - d'‖ + ‖f - f'‖) / r ^ 3 + 48 * ‖Q - Q'‖ / r ^ 4 := by ring

/-- The midpoint correction retains quadratic vector sensitivity and cubic
midpoint sensitivity; no mutual-velocity term is included in this correction. -/
theorem midpointCorrection_comparison {Q d f Q' d' f' : Plane} {r : ℝ} (hr : 1 ≤ r)
    (hd' : ‖d'‖ ≤ 2) (hf' : ‖f'‖ ≤ 2)
    (hs : Separated r Q d f) (hs' : Separated r Q' d' f') :
    ‖midpointCorrection Q d f - midpointCorrection Q' d' f'‖ ≤
      5 * (‖d - d'‖ + ‖f - f'‖) / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3 := by
  have hn' := half_sum_norms hd' hf'
  have hdiff := half_sum_differences d f d' f'
  have ha := symmetricDifference_comparison hr hn'.1 hs.2.1 hs.2.2.1 hs'.2.1 hs'.2.2.1
  have hb := symmetricDifference_comparison hr hn'.2 hs.2.2.2.1 hs.2.2.2.2 hs'.2.2.2.1 hs'.2.2.2.2
  have heq : midpointCorrection Q d f - midpointCorrection Q' d' f' =
      ((symmetricDifference Q ((d - f) / 2) - symmetricDifference Q' ((d' - f') / 2)) -
        (symmetricDifference Q ((d + f) / 2) - symmetricDifference Q' ((d' + f') / 2))) / 2 := by
    unfold midpointCorrection symmetricDifference
    ring
  rw [heq, norm_div]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (‖symmetricDifference Q ((d - f) / 2) - symmetricDifference Q' ((d' - f') / 2)‖ +
        ‖symmetricDifference Q ((d + f) / 2) - symmetricDifference Q' ((d' + f') / 2)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ ((10 * ‖(d - f) / 2 - (d' - f') / 2‖ / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3) +
        (10 * ‖(d + f) / 2 - (d' + f') / 2‖ / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num)
    _ ≤ ((10 * ((‖d - d'‖ + ‖f - f'‖) / 2) / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3) +
        (10 * ((‖d - d'‖ + ‖f - f'‖) / 2) / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3)) / 2 := by
      gcongr
      · exact hdiff.1
      · exact hdiff.2
    _ = 5 * (‖d - d'‖ + ‖f - f'‖) / r ^ 2 + 8 * ‖Q - Q'‖ / r ^ 3 := by ring

def vectorDistance (y z : Configuration) : ℝ := ‖d₁ y - d₁ z‖ + ‖d₂ y - d₂ z‖
def relativeMidpointDistance (y z : Configuration) : ℝ := ‖q y - q z‖

theorem provisional_separations {K t : ℝ} {e : Plane} {y : Configuration}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1) (hp : NeighborBootstrap.Provisional K e t y) :
    Separated ((K + t) / 2) (q y) (d₁ y) (d₂ y) ∧
      Separated ((K + t) / 2) (-q y) (d₂ y) (d₁ y) := by
  have hH : 4 ≤ K + t := by linarith
  have hinner : inner ℝ (q y) e ≤ ‖q y‖ := by
    simpa only [he, mul_one] using real_inner_le_norm (q y) e
  have hQ : K + t ≤ ‖q y‖ := hp.2.2.1.le.trans hinner
  exact ⟨NeighborBootstrap.pair_arguments hH hQ hp.1.2.le hp.2.1.2.le,
    NeighborBootstrap.pair_arguments hH (by simpa only [norm_neg] using hQ) hp.2.1.2.le hp.1.2.le⟩

/-- The actual vector-field comparison on two already-proved outgoing
regions, with every separation hypothesis discharged from (2.15). -/
theorem provisional_vector_comparison {K t : ℝ} {e : Plane} {y z : Configuration}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1)
    (hy : NeighborBootstrap.Provisional K e t y) (hz : NeighborBootstrap.Provisional K e t z) :
    ‖d₁ (field y) - d₁ (field z)‖ ≤
        192 * vectorDistance y z / (K + t) ^ 3 + 768 * relativeMidpointDistance y z / (K + t) ^ 4 ∧
      ‖d₂ (field y) - d₂ (field z)‖ ≤
        192 * vectorDistance y z / (K + t) ^ 3 + 768 * relativeMidpointDistance y z / (K + t) ^ 4 := by
  have hr : 1 ≤ (K + t) / 2 := by linarith
  have hs := provisional_separations hK ht he hy
  have hs' := provisional_separations hK ht he hz
  have hfirst := vectorRate_comparison hr hy.1.2.le hy.2.1.2.le hz.1.2.le hz.2.1.2.le hs.1 hs'.1
  have hsecond := vectorRate_comparison hr hy.2.1.2.le hy.1.2.le hz.2.1.2.le hz.1.2.le hs.2 hs'.2
  have hneg : -q y - -q z = -(q y - q z) := by abel
  rw [hneg, norm_neg] at hsecond
  constructor
  · rw [d₁_field, d₁_field]
    apply hfirst.trans_eq
    unfold vectorDistance relativeMidpointDistance
    field_simp
    ring
  · rw [d₂_field, d₂_field]
    apply hsecond.trans_eq
    unfold vectorDistance relativeMidpointDistance
    field_simp
    ring

theorem norm_four_terms (a b c d : Plane) :
    ‖-a + b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h₁ := norm_sub_le (-a + b + c) d
  have h₂ := norm_add_le (-a + b) c
  have h₃ := norm_add_le (-a) b
  rw [norm_neg] at h₃
  linarith

/-- The relative-midpoint comparison retains the integrable cubic
coefficient of the midpoint difference. Its mutual velocity has a uniform
Lipschitz coefficient on the proved pair-length annulus. -/
theorem provisional_midpoint_comparison {K t : ℝ} {e : Plane} {y z : Configuration}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1)
    (hy : NeighborBootstrap.Provisional K e t y) (hz : NeighborBootstrap.Provisional K e t z) :
    ‖q (field y) - q (field z)‖ ≤
      5 * vectorDistance y z + 128 * relativeMidpointDistance y z / (K + t) ^ 3 := by
  have hr : 1 ≤ (K + t) / 2 := by linarith
  have hH : 0 < K + t := by linarith
  have hs := provisional_separations hK ht he hy
  have hs' := provisional_separations hK ht he hz
  have hfirst := midpointCorrection_comparison hr hz.1.2.le hz.2.1.2.le hs.1 hs'.1
  have hsecond := midpointCorrection_comparison hr hz.2.1.2.le hz.1.2.le hs.2 hs'.2
  have hneg : -q y - -q z = -(q y - q z) := by abel
  rw [hneg, norm_neg] at hsecond
  have hc₁ : ‖midpointCorrection (q y) (d₁ y) (d₂ y) -
      midpointCorrection (q z) (d₁ z) (d₂ z)‖ ≤
      20 * vectorDistance y z / (K + t) ^ 2 + 64 * relativeMidpointDistance y z / (K + t) ^ 3 := by
    apply hfirst.trans_eq
    unfold vectorDistance relativeMidpointDistance
    field_simp
    ring
  have hc₂ : ‖midpointCorrection (-q y) (d₂ y) (d₁ y) -
      midpointCorrection (-q z) (d₂ z) (d₁ z)‖ ≤
      20 * vectorDistance y z / (K + t) ^ 2 + 64 * relativeMidpointDistance y z / (K + t) ^ 3 := by
    apply hsecond.trans_eq
    unfold vectorDistance relativeMidpointDistance
    field_simp
    ring
  have hk₁ : ‖kernel (d₁ y) - kernel (d₁ z)‖ ≤ 4 * ‖d₁ y - d₁ z‖ := by
    apply (norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hy.1.1.le hz.1.1.le).trans_eq
    ring
  have hk₂ : ‖kernel (d₂ y) - kernel (d₂ z)‖ ≤ 4 * ‖d₂ y - d₂ z‖ := by
    apply (norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hy.2.1.1.le hz.2.1.1.le).trans_eq
    ring
  have heq : q (field y) - q (field z) =
      -(kernel (d₁ y) - kernel (d₁ z)) + (kernel (d₂ y) - kernel (d₂ z)) +
      (midpointCorrection (q y) (d₁ y) (d₂ y) - midpointCorrection (q z) (d₁ z) (d₂ z)) -
      (midpointCorrection (-q y) (d₂ y) (d₁ y) - midpointCorrection (-q z) (d₂ z) (d₁ z)) := by
    rw [q_field, q_field]
    abel
  have hD : 0 ≤ vectorDistance y z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsmall : 40 * vectorDistance y z / (K + t) ^ 2 ≤ vectorDistance y z := by
    apply (div_le_iff₀ (sq_pos_of_pos hH)).mpr
    have hsq : 40 ≤ (K + t) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hD]
  rw [heq]
  calc
    _ ≤ ‖kernel (d₁ y) - kernel (d₁ z)‖ + ‖kernel (d₂ y) - kernel (d₂ z)‖ +
        ‖midpointCorrection (q y) (d₁ y) (d₂ y) - midpointCorrection (q z) (d₁ z) (d₂ z)‖ +
        ‖midpointCorrection (-q y) (d₂ y) (d₁ y) - midpointCorrection (-q z) (d₂ z) (d₁ z)‖ :=
      norm_four_terms _ _ _ _
    _ ≤ 4 * ‖d₁ y - d₁ z‖ + 4 * ‖d₂ y - d₂ z‖ +
        (20 * vectorDistance y z / (K + t) ^ 2 + 64 * relativeMidpointDistance y z / (K + t) ^ 3) +
        (20 * vectorDistance y z / (K + t) ^ 2 + 64 * relativeMidpointDistance y z / (K + t) ^ 3) := by gcongr
    _ = 4 * vectorDistance y z + 40 * vectorDistance y z / (K + t) ^ 2 +
        128 * relativeMidpointDistance y z / (K + t) ^ 3 := by unfold vectorDistance; ring
    _ ≤ 5 * vectorDistance y z + 128 * relativeMidpointDistance y z / (K + t) ^ 3 := by linarith

/-- The explicit initial margins already derived for the source neighborhood. -/
def InitialMargins (K : ℝ) (e : Plane) (y : Configuration) : Prop :=
  ‖d₁ y - perp e‖ ≤ 1 / 256 ∧ ‖d₂ y - -perp e‖ ≤ 1 / 256 ∧
    2 * K ≤ inner ℝ (q y) e ∧ |inner ℝ (q y) (perp e)| ≤ K / 8

/-- Actual two-orbit comparison inequalities on every finite interval,
derived from initial margins and the full ODE. Future provisional membership
and asymptotic stability are conclusions of earlier proved results, not
additional hypotheses here. The integrated uniform comparison is separate. -/
theorem comparison_from_initial {y z : ℝ → Configuration} {K T : ℝ} {e : Plane}
    (hK : 128 ≤ K) (hT : 0 ≤ T) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Icc 0 T, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Icc 0 T, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => d₁ (y s) - d₁ (z s)) (d₁ (field (y t)) - d₁ (field (z t))) t ∧
      HasDerivAt (fun s => d₂ (y s) - d₂ (z s)) (d₂ (field (y t)) - d₂ (field (z t))) t ∧
      HasDerivAt (fun s => q (y s) - q (z s)) (q (field (y t)) - q (field (z t))) t ∧
      ‖d₁ (field (y t)) - d₁ (field (z t))‖ ≤
        192 * vectorDistance (y t) (z t) / (K + t) ^ 3 +
          768 * relativeMidpointDistance (y t) (z t) / (K + t) ^ 4 ∧
      ‖d₂ (field (y t)) - d₂ (field (z t))‖ ≤
        192 * vectorDistance (y t) (z t) / (K + t) ^ 3 +
          768 * relativeMidpointDistance (y t) (z t) / (K + t) ^ 4 ∧
      ‖q (field (y t)) - q (field (z t))‖ ≤
        5 * vectorDistance (y t) (z t) +
          128 * relativeMidpointDistance (y t) (z t) / (K + t) ^ 3 := by
  have hyp := NeighborBootstrap.no_failure hK he hT hy hyfree hy₀.1 hy₀.2.1 hy₀.2.2.1 hy₀.2.2.2
  have hzp := NeighborBootstrap.no_failure hK he hT hz hzfree hz₀.1 hz₀.2.1 hz₀.2.2.1 hz₀.2.2.2
  intro t ht
  have hd₁y : HasDerivAt (fun s => d₁ (y s)) (d₁ (field (y t))) t := by
    simpa only [d₁_field] using GeneralPairs.hasDerivAt_d₁ (hy t ht)
  have hd₁z : HasDerivAt (fun s => d₁ (z s)) (d₁ (field (z t))) t := by
    simpa only [d₁_field] using GeneralPairs.hasDerivAt_d₁ (hz t ht)
  have hd₂y : HasDerivAt (fun s => d₂ (y s)) (d₂ (field (y t))) t := by
    simpa only [d₂_field] using GeneralPairs.hasDerivAt_d₂ (hy t ht)
  have hd₂z : HasDerivAt (fun s => d₂ (z s)) (d₂ (field (z t))) t := by
    simpa only [d₂_field] using GeneralPairs.hasDerivAt_d₂ (hz t ht)
  have hqy : HasDerivAt (fun s => q (y s)) (q (field (y t))) t := by
    simpa only [q_field] using GeneralPairs.hasDerivAt_q (hy t ht)
  have hqz : HasDerivAt (fun s => q (z s)) (q (field (z t))) t := by
    simpa only [q_field] using GeneralPairs.hasDerivAt_q (hz t ht)
  have hd := provisional_vector_comparison (by linarith : 16 ≤ K) ht.1 he (hyp t ht) (hzp t ht)
  have hq := provisional_midpoint_comparison (by linarith : 16 ≤ K) ht.1 he (hyp t ht) (hzp t ht)
  exact ⟨hd₁y.sub hd₁z, hd₂y.sub hd₂z, hqy.sub hqz, hd.1, hd.2, hq⟩

end EulerLean.Vortex.NeighborComparison
