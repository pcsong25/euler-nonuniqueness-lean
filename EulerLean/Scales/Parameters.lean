import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebra of the multiscale exponents

These are the parameter choices of Sections 3.1–3.2 (PDF pages 20–22) of
*Nonuniqueness of the 2D Euler Evolutions with L¹ ∩ Lᵖ Vorticity*.
The admissible Lebesgue exponent is real and satisfies `3 ≤ q`.
This module proves only algebraic leaves; it does not assert Lemma 3.1.
-/

noncomputable section

namespace EulerLean.Scales

/-- The positive time-scale exponent, δ = 1/(10q). -/
def delta (q : ℝ) : ℝ := 1 / (10 * q)

/-- The circulation exponent, β = 2 − δ. -/
def beta (q : ℝ) : ℝ := 2 - delta q

/-- The concentration exponent, E = 5δ. -/
def E (q : ℝ) : ℝ := 5 * delta q

/-- The exponent relating the configuration size to its position. -/
def rho (q : ℝ) : ℝ := 1 / (1 - 2 * delta q)

/-- The exponent of the interaction-time ratio, α = ρδ. -/
def alpha (q : ℝ) : ℝ := rho q * delta q

/-- The radial circulation exponent, νΓ = ρβ. -/
def nu (q : ℝ) : ℝ := rho q * beta q

/-- The fixed core-size coefficient in (3.1). -/
def M (q : ℝ) : ℝ := 10 + nu q + nu q ^ 2 / alpha q

/-- The residual integrability exponent of Section 3.1. -/
def kappa (q : ℝ) : ℝ := q * beta q - 2 * (q - 1) * (1 + E q)

variable {q : ℝ}

theorem q_pos (hq : 3 ≤ q) : 0 < q := by linarith

theorem delta_pos (hq : 3 ≤ q) : 0 < delta q := by
  unfold delta
  exact one_div_pos.mpr (mul_pos (by norm_num) (q_pos hq))

theorem delta_le_one_div_thirty (hq : 3 ≤ q) : delta q ≤ 1 / 30 := by
  unfold delta
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem one_sub_two_delta_pos (hq : 3 ≤ q) : 0 < 1 - 2 * delta q := by
  have := delta_le_one_div_thirty hq
  linarith

theorem beta_pos (hq : 3 ≤ q) : 0 < beta q := by
  have := delta_le_one_div_thirty hq
  unfold beta
  linarith

theorem one_lt_beta (hq : 3 ≤ q) : 1 < beta q := by
  have := delta_le_one_div_thirty hq
  unfold beta
  linarith

theorem beta_lt_two (hq : 3 ≤ q) : beta q < 2 := by
  have := delta_pos hq
  unfold beta
  linarith

theorem E_pos (hq : 3 ≤ q) : 0 < E q := by
  unfold E
  exact mul_pos (by norm_num) (delta_pos hq)

theorem E_le_one_div_six (hq : 3 ≤ q) : E q ≤ 1 / 6 := by
  have := delta_le_one_div_thirty hq
  unfold E
  linarith

theorem rho_pos (hq : 3 ≤ q) : 0 < rho q := by
  exact one_div_pos.mpr (one_sub_two_delta_pos hq)

theorem alpha_pos (hq : 3 ≤ q) : 0 < alpha q := by
  exact mul_pos (rho_pos hq) (delta_pos hq)

/-- The explicit identity α = 1/(10q−2), displayed on PDF page 21. -/
theorem alpha_eq_one_div (hq : 3 ≤ q) : alpha q = 1 / (10 * q - 2) := by
  have hq0 : q ≠ 0 := ne_of_gt (q_pos hq)
  have hd0 : 10 * q - 2 ≠ 0 := by linarith
  unfold alpha rho delta
  field_simp

theorem alpha_le_one_div_twenty_eight (hq : 3 ≤ q) : alpha q ≤ 1 / 28 := by
  rw [alpha_eq_one_div hq]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem rho_eq_one_add_two_alpha (hq : 3 ≤ q) : rho q = 1 + 2 * alpha q := by
  have hd0 := ne_of_gt (one_sub_two_delta_pos hq)
  unfold alpha rho
  field_simp
  ring

theorem one_lt_rho (hq : 3 ≤ q) : 1 < rho q := by
  rw [rho_eq_one_add_two_alpha hq]
  have := alpha_pos hq
  linarith

theorem rho_le_fifteen_div_fourteen (hq : 3 ≤ q) : rho q ≤ 15 / 14 := by
  rw [rho_eq_one_add_two_alpha hq]
  have := alpha_le_one_div_twenty_eight hq
  linarith

/-- The circulation identity νΓ = 2 + 3α from PDF page 21. -/
theorem nu_eq_two_add_three_alpha (hq : 3 ≤ q) : nu q = 2 + 3 * alpha q := by
  have hr := rho_eq_one_add_two_alpha hq
  unfold nu beta alpha at *
  nlinarith

theorem nu_pos (hq : 3 ≤ q) : 0 < nu q := by
  exact mul_pos (rho_pos hq) (beta_pos hq)

theorem two_lt_nu (hq : 3 ≤ q) : 2 < nu q := by
  rw [nu_eq_two_add_three_alpha hq]
  have := alpha_pos hq
  linarith

theorem nu_le_fifty_nine_div_twenty_eight (hq : 3 ≤ q) : nu q ≤ 59 / 28 := by
  rw [nu_eq_two_add_three_alpha hq]
  have := alpha_le_one_div_twenty_eight hq
  linarith

theorem rho_mul_beta_sub_one (hq : 3 ≤ q) : rho q * (beta q - 1) = 1 + alpha q := by
  have hr := rho_eq_one_add_two_alpha hq
  unfold beta alpha at *
  nlinarith

theorem rho_mul_E : rho q * E q = 5 * alpha q := by
  unfold E alpha
  ring

theorem nu_sub_two (hq : 3 ≤ q) : nu q - 2 = 3 * alpha q := by
  rw [nu_eq_two_add_three_alpha hq]
  ring

theorem two_mul_nu_sub_four (hq : 3 ≤ q) : 2 * nu q - 4 = 6 * alpha q := by
  rw [nu_eq_two_add_three_alpha hq]
  ring

theorem nu_add_one_add_alpha_sub_three (hq : 3 ≤ q) :
    nu q + (1 + alpha q) - 3 = 4 * alpha q := by
  rw [nu_eq_two_add_three_alpha hq]
  ring

theorem rho_mul_E_gt_four_alpha (hq : 3 ≤ q) : 4 * alpha q < rho q * E q := by
  rw [rho_mul_E]
  have := alpha_pos hq
  linarith

/-- The exact positive integrability margin on PDF page 20. -/
theorem kappa_eq (hq : 3 ≤ q) : kappa q = 9 / 10 + 1 / q := by
  have hq0 : q ≠ 0 := ne_of_gt (q_pos hq)
  unfold kappa beta E delta
  field_simp
  ring

theorem kappa_pos (hq : 3 ≤ q) : 0 < kappa q := by
  rw [kappa_eq hq]
  have := one_div_pos.mpr (q_pos hq)
  linarith

theorem E_gt_two_delta (hq : 3 ≤ q) : 2 * delta q < E q := by
  have := delta_pos hq
  unfold E
  linarith

theorem E_div_two_sub_delta : E q / 2 - delta q = 3 * delta q / 2 := by
  unfold E
  ring

theorem two_mul_E_sub_delta : 2 * E q - delta q = 9 * delta q := by
  unfold E
  ring

theorem ten_lt_M (hq : 3 ≤ q) : 10 < M q := by
  have hn := nu_pos hq
  have ha := alpha_pos hq
  have hs : 0 ≤ nu q ^ 2 / alpha q := div_nonneg (sq_nonneg _) ha.le
  unfold M
  linarith

/-- The fixed center cq = νΓ/α = 20q−1 in the proof of Lemma 3.1. -/
theorem nu_div_alpha_eq (hq : 3 ≤ q) : nu q / alpha q = 20 * q - 1 := by
  rw [nu_eq_two_add_three_alpha hq, alpha_eq_one_div hq]
  have hd0 : 10 * q - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- The completed square in (3.10), for every real index `n`. -/
theorem completed_square (hq : 3 ≤ q) (n : ℝ) :
    2 * M q + 2 * E q - 4 - 2 * nu q + 2 * alpha q * n ^ 2 - 4 * nu q * n =
      16 + 2 * E q + 2 * alpha q * (n - nu q / alpha q) ^ 2 := by
  have ha0 := ne_of_gt (alpha_pos hq)
  unfold M
  field_simp
  ring

end EulerLean.Scales
