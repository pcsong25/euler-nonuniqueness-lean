import EulerLean.Scales.Margins
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Uniform concentration and distance margins

Remaining uniform estimates from Lemma 3.1, PDF pages 22–23. Constants in
uniform bounds depend on the fixed Lebesgue exponent and polynomial degree,
and are selected independently of `L`, the scale index, and any finite cutoff.
-/

noncomputable section

open Filter
open scoped Topology

namespace EulerLean.Scales

variable {q L : ℝ}

theorem d_le_one (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) : d q L n ≤ 1 := by
  rw [d_eq_exp, Real.exp_le_one_iff]
  have hr := rho_pos hq
  have hquad := mul_nonneg hr.le (sq_nonneg (n : ℝ))
  nlinarith [mul_nonneg hL (show 0 ≤ 1 + rho q * (n : ℝ) ^ 2 by linarith)]

theorem etaStar_le_one (hq : 3 ≤ q) (hL : 0 ≤ L) : etaStar q L ≤ 1 := by
  rw [etaStar, Real.exp_le_one_iff]
  have hM := ten_lt_M hq
  nlinarith [mul_nonneg (show 0 ≤ M q by linarith) hL]

/-- The first exact identity of (3.9). -/
theorem eta_sq_div_tau_eq (q L : ℝ) (n : ℕ) :
    eta q L n ^ 2 / tau q L n = etaStar q L ^ 2 * d q L n ^ (9 * delta q) := by
  rw [eta, mul_pow, tau_eq_rpow_delta, mul_div_assoc,
    ← Real.rpow_natCast (d q L n ^ E q) 2, ← Real.rpow_mul (d_pos q L n).le,
    ← Real.rpow_sub (d_pos q L n)]
  congr 2
  unfold E
  norm_num
  ring

/-- The second exact identity of (3.9), with the original real half-powers. -/
theorem eta_half_div_tau_eq (q L : ℝ) (n : ℕ) :
    eta q L n ^ (1 / 2 : ℝ) / tau q L n =
      etaStar q L ^ (1 / 2 : ℝ) * d q L n ^ (3 * delta q / 2) := by
  rw [eta, Real.mul_rpow (etaStar_pos q L).le (Real.rpow_pos_of_pos (d_pos q L n) _).le,
    ← Real.rpow_mul (d_pos q L n).le, tau_eq_rpow_delta, mul_div_assoc,
    ← Real.rpow_sub (d_pos q L n)]
  congr 2
  unfold E
  ring

theorem eta_half_div_tau_le_one (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    eta q L n ^ (1 / 2 : ℝ) / tau q L n ≤ 1 := by
  rw [eta_half_div_tau_eq]
  have hstar := Real.rpow_le_one (etaStar_pos q L).le (etaStar_le_one hq hL)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hd := Real.rpow_le_one (d_pos q L n).le (d_le_one hq hL n)
    (show 0 ≤ 3 * delta q / 2 by have := delta_pos hq; linarith)
  exact mul_le_one₀ hstar (Real.rpow_pos_of_pos (d_pos q L n) _).le hd

/-- Physical time one is inside the support estimate, as asserted after (3.9). -/
theorem inv_tau_le_eta_neg_half (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    1 / tau q L n ≤ eta q L n ^ (-1 / 2 : ℝ) := by
  have hhalf : eta q L n ^ (1 / 2 : ℝ) ≤ tau q L n :=
    (div_le_one (tau_pos q L n)).mp (eta_half_div_tau_le_one hq hL n)
  have hi := one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos (eta_pos q L n) (1 / 2 : ℝ)) hhalf
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (eta_pos q L n).le,
    ← one_div]
  exact hi

/-- A polynomial times a fixed exponential is bounded on natural indices. -/
theorem exists_polynomial_exp_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-(n : ℝ)) ≤ B := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hshift).const_mul (Real.exp 1)
    convert hh using 1
    · ext n
      dsimp only [Function.comp_def]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    · simp
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max B 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro n
  exact (hB (Set.mem_range_self n)).trans (le_max_left _ _)

/-- Completing a square dominates a fixed Gaussian by an exponential. -/
theorem gaussian_le_exp (b c x : ℝ) (hb : 0 < b) :
    Real.exp (-b * (x - c) ^ 2) ≤ Real.exp (c + 1 / (4 * b)) * Real.exp (-x) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hidentity : c + 1 / (4 * b) - x + b * (x - c) ^ 2 =
      b * (x - c - 1 / (2 * b)) ^ 2 := by
    field_simp
    ring
  have hs := mul_nonneg hb.le (sq_nonneg (x - c - 1 / (2 * b)))
  rw [← hidentity] at hs
  linarith

/-- A fixed Gaussian absorbs every fixed polynomial, uniformly in the index. -/
theorem exists_polynomial_gaussian_bound (b c : ℝ) (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) ^ k * Real.exp (-b * ((n : ℝ) - c) ^ 2) ≤ C := by
  obtain ⟨B, hB, hbound⟩ := exists_polynomial_exp_bound k
  refine ⟨Real.exp (c + 1 / (4 * b)) * B, mul_pos (Real.exp_pos _) hB, ?_⟩
  intro n
  calc
    _ ≤ ((n : ℝ) + 1) ^ k *
        (Real.exp (c + 1 / (4 * b)) * Real.exp (-(n : ℝ))) :=
      mul_le_mul_of_nonneg_left (gaussian_le_exp b c (n : ℝ) hb)
        (pow_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith) _)
    _ = Real.exp (c + 1 / (4 * b)) *
        (((n : ℝ) + 1) ^ k * Real.exp (-(n : ℝ))) := by ring
    _ ≤ Real.exp (c + 1 / (4 * b)) * B :=
      mul_le_mul_of_nonneg_left (hbound n) (Real.exp_pos _).le

/-- Gaussian domination of the normalized variance, uniformly for L ≥ log 8. -/
theorem eta_sq_div_epsilon_le_gaussian (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n : ℕ) :
    eta q L n ^ 2 / epsilon q L n ≤
      Real.exp (-(16 + 2 * E q) * L) *
        Real.exp (-2 * alpha q * ((n : ℝ) - nu q / alpha q) ^ 2) := by
  have hL0 := L_pos_of_log_eight_le hL
  have hL1 : 1 ≤ L := one_lt_log_eight.le.trans hL
  have hr0 : 0 ≤ 1 - radialRatio L n := (sub_pos.mpr (radialRatio_lt_one hL0 n)).le
  have hr1 : 1 - radialRatio L n ≤ 1 := by have := radialRatio_pos L n; linarith
  have hfac : (1 - radialRatio L n) ^ 4 ≤ 1 := pow_le_one₀ hr0 hr1
  calc
    _ = (1 - radialRatio L n) ^ 4 * Real.exp (-L * (16 + 2 * E q +
        2 * alpha q * ((n : ℝ) - nu q / alpha q) ^ 2)) := eta_sq_div_epsilon_eq hq hL0 n
    _ ≤ Real.exp (-L * (16 + 2 * E q +
        2 * alpha q * ((n : ℝ) - nu q / alpha q) ^ 2)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcoef := mul_nonneg (show 0 ≤ 2 * alpha q by have := alpha_pos hq; linarith)
        (sq_nonneg ((n : ℝ) - nu q / alpha q))
      nlinarith [mul_nonneg (sub_nonneg.mpr hL1) hcoef]

/-- The explicit uniform bound in (3.8); C is chosen before L and the index. -/
theorem exists_variance_polynomial_bound (hq : 3 ≤ q) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, Real.log 8 ≤ L → ∀ n : ℕ,
      (1 + ell q L n) ^ m * eta q L n ^ 2 / epsilon q L n ≤
        C * L ^ m * Real.exp (-(16 + 2 * E q) * L) := by
  obtain ⟨B, hB, hGauss⟩ := exists_polynomial_gaussian_bound (2 * alpha q)
    (nu q / alpha q) (by have := alpha_pos hq; linarith) (2 * m)
  refine ⟨10 ^ m * B, mul_pos (pow_pos (by norm_num) _) hB, ?_⟩
  intro L hL n
  have hL0 := L_pos_of_log_eight_le hL
  have hP : (1 + ell q L n) ^ m ≤ (10 * L * ((n : ℝ) + 1) ^ 2) ^ m :=
    pow_le_pow_left₀ (by have := ell_nonneg hq hL n; linarith) (one_add_ell_le hq hL n) m
  have hQ : (10 * L * ((n : ℝ) + 1) ^ 2) ^ m =
      10 ^ m * L ^ m * ((n : ℝ) + 1) ^ (2 * m) := by
    rw [mul_pow, mul_pow, ← pow_mul]
  have hQ0 : 0 ≤ (10 * L * ((n : ℝ) + 1) ^ 2) ^ m :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0.le) (sq_nonneg _)) _
  have hvar0 : 0 ≤ eta q L n ^ 2 / epsilon q L n :=
    (div_pos (pow_pos (eta_pos q L n) _) (epsilon_pos hL0 q n)).le
  calc
    _ = (1 + ell q L n) ^ m * (eta q L n ^ 2 / epsilon q L n) := by ring
    _ ≤ (10 * L * ((n : ℝ) + 1) ^ 2) ^ m *
        (Real.exp (-(16 + 2 * E q) * L) *
          Real.exp (-2 * alpha q * ((n : ℝ) - nu q / alpha q) ^ 2)) :=
      mul_le_mul hP (eta_sq_div_epsilon_le_gaussian hq hL n) hvar0 hQ0
    _ = (10 ^ m * L ^ m) *
        (((n : ℝ) + 1) ^ (2 * m) *
          Real.exp (-(2 * alpha q) * ((n : ℝ) - nu q / alpha q) ^ 2)) *
        Real.exp (-(16 + 2 * E q) * L) := by rw [hQ]; ring_nf
    _ ≤ (10 ^ m * L ^ m) * B * Real.exp (-(16 + 2 * E q) * L) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hGauss n)
          (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hL0.le _)))
        (Real.exp_pos _).le
    _ = _ := by ring

theorem variance_polynomial_majorant_tendsto (hq : 3 ≤ q) (m : ℕ) (C : ℝ) :
    Tendsto (fun L : ℝ => C * L ^ m * Real.exp (-(16 + 2 * E q) * L))
      atTop (𝓝 0) := by
  have hb : 0 < 16 + 2 * E q := by have := E_pos hq; linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ)
    (16 + 2 * E q) hb).const_mul C
  simpa [Real.rpow_natCast, mul_assoc] using ht

/-- Uniform vanishing in (3.8), stated without a potentially unbounded supremum. -/
theorem variance_polynomial_uniformly_small (hq : 3 ≤ q) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      (1 + ell q L n) ^ m * eta q L n ^ 2 / epsilon q L n < ε := by
  obtain ⟨C, hC, hbound⟩ := exists_variance_polynomial_bound hq m
  have he := (variance_polynomial_majorant_tendsto hq m C).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (Real.log 8), he] with L hL hsmall
  intro n
  exact (hbound L hL n).trans_lt hsmall

theorem D_eq_exp_mul (hq : 3 ≤ q) (hL : 0 < L) (n : ℕ) :
    D q L n = Real.exp (L + 2 * alpha q * L * (n : ℝ) ^ 2) * (1 - radialRatio L n) := by
  rw [← Real.exp_log (D_pos hL q n), log_D hq hL, Real.exp_add,
    Real.exp_log (sub_pos.mpr (radialRatio_lt_one hL n))]

theorem sqrt_D_eq (hq : 3 ≤ q) (hL : 0 < L) (n : ℕ) :
    Real.sqrt (D q L n) = Real.exp (L / 2 + alpha q * L * (n : ℝ) ^ 2) *
      Real.sqrt (1 - radialRatio L n) := by
  rw [D_eq_exp_mul hq hL, Real.sqrt_mul (Real.exp_pos _).le,
    Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 2
  ring

theorem inv_sqrt_D_le (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n : ℕ) :
    1 / Real.sqrt (D q L n) ≤
      2 * Real.exp (-L / 2) * Real.exp (-alpha q * L * (n : ℝ) ^ 2) := by
  have hL0 := L_pos_of_log_eight_le hL
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - radialRatio L n) := by
    apply Real.le_sqrt_of_sq_le
    have := radialRatio_le_one_eighth hL n
    norm_num
    linarith
  have hlow : (1 / 2 : ℝ) * Real.exp (L / 2 + alpha q * L * (n : ℝ) ^ 2) ≤
      Real.sqrt (D q L n) := by
    rw [sqrt_D_eq hq hL0]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le
  calc
    1 / Real.sqrt (D q L n) ≤
        1 / ((1 / 2 : ℝ) * Real.exp (L / 2 + alpha q * L * (n : ℝ) ^ 2)) :=
      one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hlow
    _ = 2 * Real.exp (-(L / 2 + alpha q * L * (n : ℝ) ^ 2)) := by
      rw [Real.exp_neg]
      field_simp
    _ = _ := by
      rw [show -(L / 2 + alpha q * L * (n : ℝ) ^ 2) =
        -L / 2 + (-alpha q * L * (n : ℝ) ^ 2) by ring, Real.exp_add]
      ring

/-- A fixed-q bound for the distance margin, uniform over all scale indices. -/
theorem exists_distance_margin_bound (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, Real.log 8 ≤ L → ∀ n : ℕ,
      (1 + ell q L n) / Real.sqrt (D q L n) ≤ C * L * Real.exp (-L / 2) := by
  obtain ⟨B, hB, hGauss⟩ := exists_polynomial_gaussian_bound (alpha q) 0 (alpha_pos hq) 2
  refine ⟨20 * B, mul_pos (by norm_num) hB, ?_⟩
  intro L hL n
  have hL0 := L_pos_of_log_eight_le hL
  have hL1 : 1 ≤ L := one_lt_log_eight.le.trans hL
  have hExp : Real.exp (-alpha q * L * (n : ℝ) ^ 2) ≤ Real.exp (-alpha q * (n : ℝ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hcoef := mul_nonneg (alpha_pos hq).le (sq_nonneg (n : ℝ))
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1) hcoef]
  have hInv : 1 / Real.sqrt (D q L n) ≤
      2 * Real.exp (-L / 2) * Real.exp (-alpha q * (n : ℝ) ^ 2) :=
    (inv_sqrt_D_le hq hL n).trans (mul_le_mul_of_nonneg_left hExp
      (mul_nonneg (by norm_num) (Real.exp_pos _).le))
  have hroot0 : 0 ≤ 1 / Real.sqrt (D q L n) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have hpoly0 : 0 ≤ 10 * L * ((n : ℝ) + 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hL0.le) (sq_nonneg _)
  calc
    _ = (1 + ell q L n) * (1 / Real.sqrt (D q L n)) := by ring
    _ ≤ (10 * L * ((n : ℝ) + 1) ^ 2) *
        (2 * Real.exp (-L / 2) * Real.exp (-alpha q * (n : ℝ) ^ 2)) :=
      mul_le_mul (one_add_ell_le hq hL n) hInv hroot0 hpoly0
    _ = (20 * L * Real.exp (-L / 2)) *
        (((n : ℝ) + 1) ^ 2 * Real.exp (-alpha q * ((n : ℝ) - 0) ^ 2)) := by simp only [sub_zero]; ring
    _ ≤ (20 * L * Real.exp (-L / 2)) * B :=
      mul_le_mul_of_nonneg_left (hGauss n)
        (mul_nonneg (mul_nonneg (by norm_num) hL0.le) (Real.exp_pos _).le)
    _ = _ := by ring

theorem distance_margin_majorant_tendsto (C : ℝ) :
    Tendsto (fun L : ℝ => C * L * Real.exp (-L / 2)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 / 2)
    (by norm_num)).const_mul C
  convert ht using 1
  · ext L
    rw [Real.rpow_one]
    ring_nf
  · simp

/-- Uniform distance-margin convergence, with q fixed before L tends to infinity. -/
theorem distance_margin_uniformly_small (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      (1 + ell q L n) / Real.sqrt (D q L n) < ε := by
  obtain ⟨C, hC, hbound⟩ := exists_distance_margin_bound hq
  have he := (distance_margin_majorant_tendsto C).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (Real.log 8), he] with L hL hsmall
  intro n
  exact (hbound L hL n).trans_lt hsmall

/-- The supremum in (3.8), over the original infinite hierarchy. -/
def varianceMarginSup (q L : ℝ) (m : ℕ) : ℝ :=
  ⨆ n : ℕ, (1 + ell q L n) ^ m * eta q L n ^ 2 / epsilon q L n

/-- The supremum of the distance margin in Lemma 3.1. -/
def distanceMarginSup (q L : ℝ) : ℝ :=
  ⨆ n : ℕ, (1 + ell q L n) / Real.sqrt (D q L n)

theorem exists_variance_sup_bound (hq : 3 ≤ q) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, Real.log 8 ≤ L →
      varianceMarginSup q L m ≤ C * L ^ m * Real.exp (-(16 + 2 * E q) * L) := by
  obtain ⟨C, hC, hb⟩ := exists_variance_polynomial_bound hq m
  exact ⟨C, hC, fun L hL => ciSup_le (hb L hL)⟩

theorem varianceMarginSup_nonneg (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (m : ℕ) :
    0 ≤ varianceMarginSup q L m := by
  obtain ⟨C, hC, hb⟩ := exists_variance_polynomial_bound hq m
  have hbounded : BddAbove (Set.range (fun n : ℕ =>
      (1 + ell q L n) ^ m * eta q L n ^ 2 / epsilon q L n)) :=
    ⟨C * L ^ m * Real.exp (-(16 + 2 * E q) * L), by rintro y ⟨n, rfl⟩; exact hb L hL n⟩
  have hz : 0 ≤ (1 + ell q L 0) ^ m * eta q L 0 ^ 2 / epsilon q L 0 := by
    apply div_nonneg _ (epsilon_pos (L_pos_of_log_eight_le hL) q 0).le
    exact mul_nonneg (pow_nonneg (by have := ell_nonneg hq hL 0; linarith) _) (sq_nonneg _)
  exact hz.trans (le_ciSup hbounded 0)

/-- The literal supremum limit in (3.8). -/
theorem varianceMarginSup_tendsto (hq : 3 ≤ q) (m : ℕ) :
    Tendsto (fun L : ℝ => varianceMarginSup q L m) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_variance_sup_bound hq m
  apply squeeze_zero' _ _ (variance_polynomial_majorant_tendsto hq m C)
  · filter_upwards [eventually_ge_atTop (Real.log 8)] with L hL
    exact varianceMarginSup_nonneg hq hL m
  · filter_upwards [eventually_ge_atTop (Real.log 8)] with L hL
    exact hb L hL

theorem exists_distance_sup_bound (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, Real.log 8 ≤ L →
      distanceMarginSup q L ≤ C * L * Real.exp (-L / 2) := by
  obtain ⟨C, hC, hb⟩ := exists_distance_margin_bound hq
  exact ⟨C, hC, fun L hL => ciSup_le (hb L hL)⟩

theorem distanceMarginSup_nonneg (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) :
    0 ≤ distanceMarginSup q L := by
  obtain ⟨C, hC, hb⟩ := exists_distance_margin_bound hq
  have hbounded : BddAbove (Set.range (fun n : ℕ =>
      (1 + ell q L n) / Real.sqrt (D q L n))) :=
    ⟨C * L * Real.exp (-L / 2), by rintro y ⟨n, rfl⟩; exact hb L hL n⟩
  have hz : 0 ≤ (1 + ell q L 0) / Real.sqrt (D q L 0) :=
    div_nonneg (by have := ell_nonneg hq hL 0; linarith) (Real.sqrt_nonneg _)
  exact hz.trans (le_ciSup hbounded 0)

/-- The literal supremum limit of the distance margin. -/
theorem distanceMarginSup_tendsto (hq : 3 ≤ q) :
    Tendsto (fun L : ℝ => distanceMarginSup q L) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_distance_sup_bound hq
  apply squeeze_zero' _ _ (distance_margin_majorant_tendsto C)
  · filter_upwards [eventually_ge_atTop (Real.log 8)] with L hL
    exact distanceMarginSup_nonneg hq hL
  · filter_upwards [eventually_ge_atTop (Real.log 8)] with L hL
    exact hb L hL

end EulerLean.Scales
