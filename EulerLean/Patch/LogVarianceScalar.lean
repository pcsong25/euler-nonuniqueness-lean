import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import EulerLean.Patch.LogEnergyIntegrability

/-!
# The source quadratic/logarithmic scalar comparison

Source: page75, the inequality immediately before the variance/deficit
estimate. Convexity of the actual exponential proves the exact chord
coefficient; no logarithmic-control inequality is assumed.
-/

namespace EulerLean.Patch.LogVarianceScalar

open Set

theorem sq_le_one_add_log_ratio {a x : ℝ} (ha : 1 < a) (hx : 1 ≤ x) (hxa : x ≤ a) :
    x ^ 2 ≤ 1 + (a ^ 2 / Real.log a) * Real.log x := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlxa : Real.log x ≤ Real.log a := Real.log_le_log hx0 hxa
  let t := Real.log x / Real.log a
  have ht0 : 0 ≤ t := div_nonneg hlx hla.le
  have ht1 : t ≤ 1 := (div_le_one hla).mpr hlxa
  have he := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (2 * Real.log a))
    (sub_nonneg.mpr ht1) ht0 (show (1 - t) + t = 1 by ring)
  have harg : (1 - t) • (0 : ℝ) + t • (2 * Real.log a) = 2 * Real.log x := by
    dsimp [t]
    field_simp
    ring
  have hexa : Real.exp (2 * Real.log a) = a ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log ha0, ← pow_two]
  have hexx : Real.exp (2 * Real.log x) = x ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hx0, ← pow_two]
  rw [harg, hexx, hexa, Real.exp_zero] at he
  simp only [smul_eq_mul, mul_one] at he
  have heq : t * a ^ 2 = (a ^ 2 / Real.log a) * Real.log x := by dsimp [t]; ring
  rw [← heq]
  linarith

/-- The exact coefficient displayed on source page75, including r=0
and the entire inner region r≤2η. -/
theorem radius_sq_le_log_plus {η R r : ℝ} (hη : 0 < η) (hηR : η < R)
    (hr : 0 ≤ r) (hrR : r ≤ 2 * R) :
    r ^ 2 ≤ 4 * η ^ 2 + (4 * R ^ 2 / Real.log (R / η)) * max 0 (Real.log (r / (2 * η))) := by
  have ha : 1 < R / η := (one_lt_div hη).mpr hηR
  have hlog : 0 < Real.log (R / η) := Real.log_pos ha
  have hcoef : 0 ≤ 4 * R ^ 2 / Real.log (R / η) := div_nonneg (by positivity) hlog.le
  by_cases hin : r ≤ 2 * η
  · have hsq : r ^ 2 ≤ 4 * η ^ 2 := by nlinarith
    exact hsq.trans (le_add_of_nonneg_right (mul_nonneg hcoef (le_max_left _ _)))
  have hrη : 2 * η < r := lt_of_not_ge hin
  have hx : 1 ≤ r / (2 * η) := (one_le_div (by positivity : 0 < 2 * η)).mpr hrη.le
  have hxa : r / (2 * η) ≤ R / η := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * η) hη).mpr
    nlinarith
  have hb := sq_le_one_add_log_ratio ha hx hxa
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * η ^ 2 by positivity)
  have heq : (4 * η ^ 2) * (r / (2 * η)) ^ 2 = r ^ 2 := by field_simp; ring
  have hright : (4 * η ^ 2) *
      (1 + ((R / η) ^ 2 / Real.log (R / η)) * Real.log (r / (2 * η))) =
      4 * η ^ 2 + (4 * R ^ 2 / Real.log (R / η)) * Real.log (r / (2 * η)) := by
    field_simp
  rw [heq, hright] at hmul
  rw [max_eq_right (Real.log_nonneg hx)]
  exact hmul

end EulerLean.Patch.LogVarianceScalar
