import EulerLean.Scales.Hierarchy
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform scale margins

This module proves individual conclusions of Lemma 3.1, PDF pages 22–23.
It uses the fixed hierarchy of (3.1); the approximation cutoff does not appear.
-/

noncomputable section

namespace EulerLean.Scales

variable {q L : ℝ}

theorem one_lt_log_eight : (1 : ℝ) < Real.log 8 := by
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have he : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    calc
      Real.log (8 : ℝ) = Real.log ((2 : ℝ) ^ 3) := by norm_num
      _ = 3 * Real.log 2 := Real.log_pow (2 : ℝ) 3
  norm_num at hb
  linarith

theorem L_pos_of_log_eight_le (hL : Real.log 8 ≤ L) : 0 < L := by
  have := one_lt_log_eight
  linarith

theorem exp_neg_L_le_one_eighth (hL : Real.log 8 ≤ L) : Real.exp (-L) ≤ 1 / 8 := by
  calc
    Real.exp (-L) ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr (neg_le_neg hL)
    _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem radialRatio_le_one_eighth (hL : Real.log 8 ≤ L) (n : ℕ) :
    radialRatio L n ≤ 1 / 8 := by
  apply le_trans _ (exp_neg_L_le_one_eighth hL)
  rw [radialRatio_eq_exp]
  apply Real.exp_le_exp.mpr
  have hL0 := L_pos_of_log_eight_le hL
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

theorem positionRatio_le_one_eighth (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n : ℕ) :
    positionRatio q L n ≤ 1 / 8 := by
  apply le_trans _ (exp_neg_L_le_one_eighth hL)
  rw [positionRatio_eq_exp hq]
  apply Real.exp_le_exp.mpr
  have hL0 := L_pos_of_log_eight_le hL
  have ha := alpha_pos hq
  nlinarith [mul_nonneg (mul_pos ha hL0).le (sq_nonneg (n : ℝ))]

theorem seven_le_D (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n : ℕ) : 7 ≤ D q L n := by
  rw [D_eq_one_sub_radialRatio_div, le_div_iff₀ (positionRatio_pos q L n)]
  have := radialRatio_le_one_eighth hL n
  have := positionRatio_le_one_eighth hq hL n
  linarith

theorem log_one_sub_radialRatio_nonpos (hL : 0 < L) (n : ℕ) :
    Real.log (1 - radialRatio L n) ≤ 0 := by
  exact Real.log_nonpos (sub_pos.mpr (radialRatio_lt_one hL n)).le
    (by have := radialRatio_pos L n; linarith)

theorem ell_nonneg (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n : ℕ) : 0 ≤ ell q L n := by
  rw [ell_eq_log_sigma_log_D (L_pos_of_log_eight_le hL)]
  have hlogD : 0 ≤ Real.log (D q L n) := Real.log_nonneg (by have := seven_le_D hq hL n; linarith)
  have hlogs : Real.log (sigma q L n) ≤ 0 := by
    rw [log_sigma]
    have hprod := mul_pos (rho_pos hq) (L_pos_of_log_eight_le hL)
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hb := beta_pos hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hlogs]

/-- The polynomial coefficient estimate used for (3.4). -/
theorem ell_polynomial_le (hq : 3 ≤ q) (n : ℕ) :
    4 + 8 * alpha q * (n : ℝ) ^ 2 + 2 * nu q * (2 * (n : ℝ) + 1) ≤
      9 * ((n : ℝ) + 1) ^ 2 := by
  have ha := alpha_le_one_div_twenty_eight hq
  have hv := nu_le_fifty_nine_div_twenty_eight hq
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hquad := mul_le_mul_of_nonneg_right (show 8 * alpha q ≤ 2 / 7 by linarith)
    (sq_nonneg (n : ℝ))
  have hlin := mul_le_mul_of_nonneg_right (show 2 * nu q ≤ 59 / 14 by linarith)
    (show 0 ≤ 2 * (n : ℝ) + 1 by linarith)
  nlinarith [sq_nonneg (n : ℝ)]

/-- The upper bound in (3.4), uniform over all natural indices. -/
theorem one_add_ell_le (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n : ℕ) :
    1 + ell q L n ≤ 10 * L * ((n : ℝ) + 1) ^ 2 := by
  have hL0 := L_pos_of_log_eight_le hL
  have hp := mul_le_mul_of_nonneg_left (ell_polynomial_le hq n) hL0.le
  have hlog := log_one_sub_radialRatio_nonpos hL0 n
  rw [ell_eq hq hL0]
  have hL1 : 1 ≤ L := le_trans one_lt_log_eight.le hL
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have hlast := mul_le_mul_of_nonneg_left hsq hL0.le
  nlinarith

/-- The exact first logarithmic identity in (3.10). -/
theorem log_eta_sq_div_epsilon (hq : 3 ≤ q) (hL : 0 < L) (n : ℕ) :
    Real.log (eta q L n ^ 2 / epsilon q L n) =
      4 * Real.log (1 - radialRatio L n) -
        L * (2 * M q + 2 * E q - 4 - 2 * nu q +
          2 * alpha q * (n : ℝ) ^ 2 - 4 * nu q * (n : ℝ)) := by
  have he : -Real.log (epsilon q L n) = ell q L n := by
    rw [ell, Real.log_div one_ne_zero (ne_of_gt (epsilon_pos hL q n)), Real.log_one]
    ring
  rw [Real.log_div (ne_of_gt (pow_pos (eta_pos q L n) 2)) (ne_of_gt (epsilon_pos hL q n)),
    Real.log_pow, sub_eq_add_neg, he, eta_eq_exp, Real.log_exp, ell_eq hq hL]
  ring

/-- The exact completed-square logarithmic forcing identity. -/
theorem log_eta_sq_div_epsilon_completed_square (hq : 3 ≤ q) (hL : 0 < L) (n : ℕ) :
    Real.log (eta q L n ^ 2 / epsilon q L n) =
      4 * Real.log (1 - radialRatio L n) -
        L * (16 + 2 * E q + 2 * alpha q * ((n : ℝ) - nu q / alpha q) ^ 2) := by
  rw [log_eta_sq_div_epsilon hq hL, completed_square hq]

/-- Equation (3.7), including the original factor `(1−qₙ)^4`. -/
theorem eta_sq_div_epsilon_eq (hq : 3 ≤ q) (hL : 0 < L) (n : ℕ) :
    eta q L n ^ 2 / epsilon q L n = (1 - radialRatio L n) ^ 4 *
      Real.exp (-L * (16 + 2 * E q +
        2 * alpha q * ((n : ℝ) - nu q / alpha q) ^ 2)) := by
  rw [← Real.exp_log (div_pos (pow_pos (eta_pos q L n) 2) (epsilon_pos hL q n)),
    log_eta_sq_div_epsilon_completed_square hq hL, sub_eq_add_neg, Real.exp_add]
  have hr : 0 < 1 - radialRatio L n := sub_pos.mpr (radialRatio_lt_one hL n)
  rw [show 4 * Real.log (1 - radialRatio L n) =
    Real.log ((1 - radialRatio L n) ^ 4) by rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos hr 4)]
  congr 2
  ring

/-- The exact finite telescoping identity underlying the constant 12. -/
theorem quadratic_geometric_partial_sum (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) =
      12 - (2 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 12) * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

theorem quadratic_geometric_partial_sum_le (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) ≤ 12 := by
  rw [quadratic_geometric_partial_sum]
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpoly : 0 ≤ 2 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 12 := by nlinarith [sq_nonneg (N : ℝ)]
  have := mul_nonneg hpoly (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N)
  linarith

theorem quadratic_geometric_summable :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by
  exact summable_of_sum_range_le
    (fun j => mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))
    quadratic_geometric_partial_sum_le

theorem quadratic_geometric_tsum_le_twelve :
    (∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) ≤ 12 := by
  exact Real.tsum_le_of_sum_range_le
    (fun j => mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))
    quadratic_geometric_partial_sum_le

theorem shifted_index_sq_bound (n j : ℕ) :
    (((n + 1 + j : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 * ((j : ℝ) + 1) ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlin : (n : ℝ) + 1 + (j : ℝ) + 1 ≤ ((n : ℝ) + 2) * ((j : ℝ) + 1) := by
    nlinarith [mul_nonneg hn hj]
  have hleft : 0 ≤ (n : ℝ) + 1 + (j : ℝ) + 1 := by linarith
  have hright : 0 ≤ ((n : ℝ) + 2) * ((j : ℝ) + 1) :=
    mul_nonneg (by linarith) (by linarith)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hlin) (add_nonneg hright hleft)]

theorem shifted_index_gap_bound (n j : ℕ) :
    2 * (n : ℝ) + 1 + 3 * (j : ℝ) ≤
      ((n + 1 + j : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
  have hj := sq_add_sub_sq_ge 0 j
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  norm_num only [Nat.zero_add, Nat.cast_zero, zero_pow, sub_zero] at hj
  push_cast
  nlinarith [mul_nonneg hn hj0]

theorem exp_neg_three_alpha_L_le_half (hsep : Real.log 2 ≤ 3 * alpha q * L) :
    Real.exp (-3 * alpha q * L) ≤ 1 / 2 := by
  calc
    Real.exp (-3 * alpha q * L) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem tau_shifted_ratio_le (hq : 3 ≤ q) (hL : 0 < L)
    (hsep : Real.log 2 ≤ 3 * alpha q * L) (n j : ℕ) :
    tau q L (n + 1 + j) / tau q L n ≤
      Real.exp (-alpha q * L * (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ j := by
  have haL := mul_pos (alpha_pos hq) hL
  calc
    tau q L (n + 1 + j) / tau q L n ≤
        Real.exp (-alpha q * L * (2 * (n : ℝ) + 1)) *
          Real.exp (-3 * alpha q * L) ^ j := by
      rw [tau_div_tau_eq_exp,
        ← Real.rpow_natCast (Real.exp (-3 * alpha q * L)) j, ← Real.exp_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs := shifted_index_gap_bound n j
      nlinarith [mul_nonneg haL.le (sub_nonneg.mpr hs)]
    _ ≤ Real.exp (-alpha q * L * (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_three_alpha_L_le_half hsep) j)
        (Real.exp_pos _).le

theorem weighted_time_term_le (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3 * alpha q * L) (n j : ℕ) :
    tau q L (n + 1 + j) * (1 + ell q L (n + 1 + j)) / tau q L n ≤
      (10 * L * ((n : ℝ) + 2) ^ 2 * Real.exp (-alpha q * L * (2 * (n : ℝ) + 1))) *
        (((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by
  have hL0 := L_pos_of_log_eight_le hL
  have hratio := tau_shifted_ratio_le hq hL0 hsep n j
  have hell := (one_add_ell_le hq hL (n + 1 + j)).trans
    (mul_le_mul_of_nonneg_left (shifted_index_sq_bound n j)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hL0.le))
  have hell0 : 0 ≤ 1 + ell q L (n + 1 + j) := by
    have := ell_nonneg hq hL (n + 1 + j)
    linarith
  have hratio0 : 0 ≤ Real.exp (-alpha q * L * (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ j :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (by norm_num) _)
  calc
    tau q L (n + 1 + j) * (1 + ell q L (n + 1 + j)) / tau q L n =
        (tau q L (n + 1 + j) / tau q L n) * (1 + ell q L (n + 1 + j)) := by ring
    _ ≤ (Real.exp (-alpha q * L * (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ j) *
        (10 * L * (((n : ℝ) + 2) ^ 2 * ((j : ℝ) + 1) ^ 2)) :=
      mul_le_mul hratio hell hell0 hratio0
    _ = _ := by ring

theorem summable_weighted_time_tail (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3 * alpha q * L) (n : ℕ) :
    Summable (fun j : ℕ =>
      tau q L (n + 1 + j) * (1 + ell q L (n + 1 + j)) / tau q L n) := by
  apply Summable.of_nonneg_of_le _ (weighted_time_term_le hq hL hsep n)
    (quadratic_geometric_summable.mul_left _)
  intro j
  apply div_nonneg _ (tau_pos q L n).le
  apply mul_nonneg (tau_pos q L _).le
  have := ell_nonneg hq hL (n + 1 + j)
  linarith

/-- Equation (3.5), with k > n written as k = n+1+j. -/
theorem weighted_time_tail_le (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3 * alpha q * L) (n : ℕ) :
    (∑' j : ℕ, tau q L (n + 1 + j) * (1 + ell q L (n + 1 + j)) / tau q L n) ≤
      120 * L * ((n : ℝ) + 2) ^ 2 * Real.exp (-alpha q * L * (2 * (n : ℝ) + 1)) := by
  have hL0 := L_pos_of_log_eight_le hL
  have hc : 0 ≤ 10 * L * ((n : ℝ) + 2) ^ 2 * Real.exp (-alpha q * L * (2 * (n : ℝ) + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0.le) (sq_nonneg _)) (Real.exp_pos _).le
  calc
    _ ≤ ∑' j : ℕ,
        (10 * L * ((n : ℝ) + 2) ^ 2 * Real.exp (-alpha q * L * (2 * (n : ℝ) + 1))) *
          (((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) :=
      (summable_weighted_time_tail hq hL hsep n).tsum_le_tsum
        (weighted_time_term_le hq hL hsep n) (quadratic_geometric_summable.mul_left _)
    _ = (10 * L * ((n : ℝ) + 2) ^ 2 * Real.exp (-alpha q * L * (2 * (n : ℝ) + 1))) *
        (∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := tsum_mul_left
    _ ≤ (10 * L * ((n : ℝ) + 2) ^ 2 * Real.exp (-alpha q * L * (2 * (n : ℝ) + 1))) * 12 :=
      mul_le_mul_of_nonneg_left quadratic_geometric_tsum_le_twelve hc
    _ = _ := by ring

theorem summable_weighted_time (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3 * alpha q * L) :
    Summable (fun k : ℕ => tau q L k * (1 + ell q L k)) := by
  have hs : Summable (fun k : ℕ => tau q L k * (1 + ell q L k) / tau q L 0) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.zero_add, Nat.add_comm] using summable_weighted_time_tail hq hL hsep 0
  exact (summable_div_const_iff (ne_of_gt (tau_pos q L 0))).mp hs

/-- Equation (3.6), including the source constant 490. -/
theorem weighted_time_sum_le (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3 * alpha q * L) :
    (∑' k : ℕ, tau q L k * (1 + ell q L k)) ≤ 490 * L * Real.exp (-delta q * L) := by
  have hL0 := L_pos_of_log_eight_le hL
  have hs : Summable (fun k : ℕ => tau q L k * (1 + ell q L k) / tau q L 0) :=
    (summable_weighted_time hq hL hsep).div_const _
  have htail := weighted_time_tail_le hq hL hsep 0
  have hExp : Real.exp (-(alpha q * L)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_pos (alpha_pos hq) hL0
    nlinarith
  have htail' : (∑' k : ℕ, tau q L (k + 1) * (1 + ell q L (k + 1)) / tau q L 0) ≤ 480 * L := by
    have hexp := mul_le_mul_of_nonneg_left hExp (show 0 ≤ 480 * L by linarith)
    norm_num [Nat.add_comm] at htail
    nlinarith
  have hzero := one_add_ell_le hq hL 0
  norm_num at hzero
  have hnorm : (∑' k : ℕ, tau q L k * (1 + ell q L k) / tau q L 0) ≤ 490 * L := by
    rw [hs.tsum_eq_zero_add]
    have heq : tau q L 0 * (1 + ell q L 0) / tau q L 0 = 1 + ell q L 0 := by
      field_simp [ne_of_gt (tau_pos q L 0)]
    rw [heq]
    linarith
  rw [tsum_div_const, div_le_iff₀ (tau_pos q L 0)] at hnorm
  have htau0 : tau q L 0 = Real.exp (-delta q * L) := by
    rw [tau_eq_exp]
    simpa using congrArg Real.exp (show -L * delta q = -delta q * L by ring)
  calc
    _ ≤ 490 * L * tau q L 0 := hnorm
    _ = _ := by rw [htau0]

end EulerLean.Scales
