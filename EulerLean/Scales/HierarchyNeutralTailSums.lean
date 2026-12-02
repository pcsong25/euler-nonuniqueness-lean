import EulerLean.Scales.ExteriorHierarchySums

/-!
# Finite neutral upper-tail weights

The three scalar Gaussian sums used by the neutral upper-source estimates on
printed pages 45 and 48. These are the original hierarchy and literal finite
cutoff. No transported quantity, graph envelope or stage hypothesis occurs.
The mixed Hessian weight is combined before any monotonicity estimate.
-/

noncomputable section
namespace EulerLean.Scales.HierarchyNeutralTailSums
open ExteriorHierarchySums

private theorem decay {L r : ℝ} (hL : Real.log 8 ≤ L) (hr : 1 ≤ r) :
    Real.log 2 ≤ L * r := by
  have hL0 := (L_pos_of_log_eight_le hL).le
  have hlog : Real.log 2 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  exact (hlog.trans hL).trans (le_mul_of_one_le_right hL0 hr)

/-- Squared circulation on the original finite upper tail. Empty tails are allowed. -/
theorem circulation_sq_sum {q L : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n N : ℕ) :
    (∑ j ∈ Finset.Ico (n+1) (N+1), Gamma q L j ^ 2) ≤
      2 * Gamma q L (n+1) ^ 2 := by
  have hnu := two_lt_nu hq
  have heq (j : ℕ) : Gamma q L j ^ 2 = h L ^ (2 * beta q) * R L j ^ (2 * nu q) := by
    rw [Gamma_eq_exp, pow_two, ← Real.exp_add, h, ← Real.exp_mul,
      radius_power_eq_exp, ← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
  have hs := radius_power_sum_le (L_pos_of_log_eight_le hL).le
    (show 0 < 2 * nu q by linarith) (decay hL (by linarith : 1 ≤ 2 * nu q))
    (n+1) ((N+1)-(n+1))
  calc
    _ ≤ h L ^ (2 * beta q) * (2 * R L (n+1) ^ (2 * nu q)) :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (h_pos L) _).le
    _ = _ := by ring

/-- Circulation times squared configuration size on the same finite tail. -/
theorem circulation_size_sq_sum {q L : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n N : ℕ) :
    (∑ j ∈ Finset.Ico (n+1) (N+1), Gamma q L j * d q L j ^ 2) ≤
      2 * (Gamma q L (n+1) * d q L (n+1) ^ 2) := by
  have hnu := two_lt_nu hq
  have hrho := rho_pos hq
  have heq (j : ℕ) : Gamma q L j * d q L j ^ 2 =
      h L ^ (beta q + 2) * R L j ^ (nu q + 2 * rho q) := by
    simp only [Gamma_eq_exp, d_eq_exp, pow_two]
    rw [← Real.exp_add, ← Real.exp_add, h, ← Real.exp_mul, radius_power_eq_exp, ← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
  have hs := radius_power_sum_le (L_pos_of_log_eight_le hL).le
    (show 0 < nu q + 2 * rho q by linarith)
    (decay hL (by linarith : 1 ≤ nu q + 2 * rho q)) (n+1) ((N+1)-(n+1))
  calc
    _ ≤ h L ^ (beta q + 2) * (2 * R L (n+1) ^ (nu q + 2 * rho q)) :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (h_pos L) _).le
    _ = _ := by ring

/-- The negative Hessian exponent is kept inside its exact positive Gaussian weight. -/
theorem hessian_circulation_sq_sum {q L : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (n N : ℕ) :
    (∑ j ∈ Finset.Ico (n+1) (N+1), R L (j-1) ^ (nu q-3) * Gamma q L j ^ 2) ≤
      2 * (R L n ^ (nu q-3) * Gamma q L (n+1) ^ 2) := by
  have mixed_weight (j : ℕ) :
      R L j ^ (nu q - 3) * Gamma q L (j+1) ^ 2 =
        h L ^ (2 * beta q) * radialRatio L j ^ (2 * nu q) * R L j ^ (3 * nu q - 3) := by
    rw [Gamma_eq_exp, pow_two, radius_power_eq_exp, ← Real.exp_add, ← Real.exp_add,
      h, ← Real.exp_mul, radialRatio_eq_exp, ← Real.exp_mul,
      radius_power_eq_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring

  have hL0 := (L_pos_of_log_eight_le hL).le
  have hnu := two_lt_nu hq
  have hratio (k : ℕ) : radialRatio L (n+k) ^ (2 * nu q) ≤ radialRatio L n ^ (2 * nu q) := by
    apply Real.rpow_le_rpow (radialRatio_pos L _).le _ (by linarith)
    rw [radialRatio_eq_exp, radialRatio_eq_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [mul_nonneg hL0 hk]
  rw [Finset.sum_Ico_eq_sum_range]
  have hnat (k : ℕ) : n + 1 + k = (n+k)+1 := Nat.add_right_comm n 1 k
  simp_rw [hnat, Nat.add_sub_cancel, mixed_weight]
  have hs := radius_power_sum_le hL0 (show 0 < 3 * nu q - 3 by linarith)
    (decay hL (by linarith : 1 ≤ 3 * nu q - 3)) n ((N+1)-(n+1))
  calc
    _ ≤ ∑ k ∈ Finset.range ((N+1)-(n+1)),
        h L ^ (2 * beta q) * radialRatio L n ^ (2 * nu q) * R L (n+k) ^ (3 * nu q-3) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hratio k) (Real.rpow_pos_of_pos (h_pos L) _).le)
        (Real.rpow_pos_of_pos (R_pos L _) _).le
    _ = (h L ^ (2 * beta q) * radialRatio L n ^ (2 * nu q)) *
        ∑ k ∈ Finset.range ((N+1)-(n+1)), R L (n+k) ^ (3 * nu q-3) := by rw [Finset.mul_sum]
    _ ≤ (h L ^ (2 * beta q) * radialRatio L n ^ (2 * nu q)) *
        (2 * R L n ^ (3 * nu q-3)) := mul_le_mul_of_nonneg_left hs
          (mul_nonneg (Real.rpow_pos_of_pos (h_pos L) _).le
            (Real.rpow_pos_of_pos (radialRatio_pos L n) _).le)
    _ = _ := by ring

end EulerLean.Scales.HierarchyNeutralTailSums
