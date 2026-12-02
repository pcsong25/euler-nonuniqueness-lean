import EulerLean.Scales.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The fixed multiscale hierarchy

These definitions reproduce (3.1) and the ratios of Section 3.2, PDF page 21.
The index ranges over the one infinite hierarchy; no cutoff is a parameter.
Powers with real exponents are `Real.rpow`. Exponential formulas below are
proved identities for those original definitions.
-/

noncomputable section

namespace EulerLean.Scales

/-- The spatial prefactor h = exp(−L). -/
def h (L : ℝ) : ℝ := Real.exp (-L)

/-- The radial location Rₙ = exp(−Ln²). -/
def R (L : ℝ) (n : ℕ) : ℝ := Real.exp (-L * (n : ℝ) ^ 2)

/-- The configuration size dₙ = h Rₙ^ρ. -/
def d (q L : ℝ) (n : ℕ) : ℝ := h L * R L n ^ rho q

/-- The circulation magnitude Γₙ = dₙ^β. -/
def Gamma (q L : ℝ) (n : ℕ) : ℝ := d q L n ^ beta q

/-- The physical interaction time τₙ = dₙ²/Γₙ. -/
def tau (q L : ℝ) (n : ℕ) : ℝ := d q L n ^ 2 / Gamma q L n

/-- The fixed core prefactor η* = exp(−ML). -/
def etaStar (q L : ℝ) : ℝ := Real.exp (-M q * L)

/-- The normalized core radius ηₙ = η* dₙ^E. -/
def eta (q L : ℝ) (n : ℕ) : ℝ := etaStar q L * d q L n ^ E q

/-- The physical patch radius aₙ = dₙηₙ. -/
def a (q L : ℝ) (n : ℕ) : ℝ := d q L n * eta q L n

/-- The radial ratio qₙ, distinct from the Lebesgue exponent `q`. -/
def radialRatio (L : ℝ) (n : ℕ) : ℝ := R L (n + 1) / R L n

/-- The configuration-size ratio σₙ = dₙ₊₁/dₙ. -/
def sigma (q L : ℝ) (n : ℕ) : ℝ := d q L (n + 1) / d q L n

/-- The interaction-time ratio rₙ = τₙ₊₁/τₙ. -/
def timeRatio (q L : ℝ) (n : ℕ) : ℝ := tau q L (n + 1) / tau q L n

/-- The relative configuration size pₙ = dₙ/Rₙ. -/
def positionRatio (q L : ℝ) (n : ℕ) : ℝ := d q L n / R L n

/-- The normalized distance Dₙ = (Rₙ−Rₙ₊₁)/dₙ. -/
def D (q L : ℝ) (n : ℕ) : ℝ := (R L n - R L (n + 1)) / d q L n

/-- The second-moment forcing size εₙ = σₙ^(2β) Dₙ^(−4). -/
def epsilon (q L : ℝ) (n : ℕ) : ℝ :=
  sigma q L n ^ (2 * beta q) * D q L n ^ (-4 : ℤ)

/-- The logarithmic comparison time ℓₙ = log(1/εₙ). -/
def ell (q L : ℝ) (n : ℕ) : ℝ := Real.log (1 / epsilon q L n)

variable {q L : ℝ}

theorem h_pos (L : ℝ) : 0 < h L := Real.exp_pos _

theorem R_pos (L : ℝ) (n : ℕ) : 0 < R L n := Real.exp_pos _

theorem d_pos (q L : ℝ) (n : ℕ) : 0 < d q L n :=
  mul_pos (h_pos L) (Real.rpow_pos_of_pos (R_pos L n) _)

theorem Gamma_pos (q L : ℝ) (n : ℕ) : 0 < Gamma q L n :=
  Real.rpow_pos_of_pos (d_pos q L n) _

theorem tau_pos (q L : ℝ) (n : ℕ) : 0 < tau q L n :=
  div_pos (pow_pos (d_pos q L n) _) (Gamma_pos q L n)

theorem etaStar_pos (q L : ℝ) : 0 < etaStar q L := Real.exp_pos _

theorem eta_pos (q L : ℝ) (n : ℕ) : 0 < eta q L n :=
  mul_pos (etaStar_pos q L) (Real.rpow_pos_of_pos (d_pos q L n) _)

theorem a_pos (q L : ℝ) (n : ℕ) : 0 < a q L n :=
  mul_pos (d_pos q L n) (eta_pos q L n)

theorem radialRatio_pos (L : ℝ) (n : ℕ) : 0 < radialRatio L n :=
  div_pos (R_pos L _) (R_pos L _)

theorem sigma_pos (q L : ℝ) (n : ℕ) : 0 < sigma q L n :=
  div_pos (d_pos q L _) (d_pos q L _)

theorem timeRatio_pos (q L : ℝ) (n : ℕ) : 0 < timeRatio q L n :=
  div_pos (tau_pos q L _) (tau_pos q L _)

theorem positionRatio_pos (q L : ℝ) (n : ℕ) : 0 < positionRatio q L n :=
  div_pos (d_pos q L _) (R_pos L _)

theorem d_eq_exp (q L : ℝ) (n : ℕ) :
    d q L n = Real.exp (-L * (1 + rho q * (n : ℝ) ^ 2)) := by
  unfold d h R
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

theorem d_rpow_eq_exp (q L : ℝ) (n : ℕ) (r : ℝ) :
    d q L n ^ r = Real.exp (-L * (1 + rho q * (n : ℝ) ^ 2) * r) := by
  rw [d_eq_exp, ← Real.exp_mul]

/-- The second equality for τₙ in (3.1). -/
theorem tau_eq_rpow_delta (q L : ℝ) (n : ℕ) : tau q L n = d q L n ^ delta q := by
  unfold tau Gamma
  rw [← Real.rpow_natCast, ← Real.rpow_sub (d_pos q L n)]
  congr 1
  unfold beta
  push_cast
  ring

theorem Gamma_eq_exp (q L : ℝ) (n : ℕ) :
    Gamma q L n = Real.exp (-L * (beta q + nu q * (n : ℝ) ^ 2)) := by
  rw [Gamma, d_rpow_eq_exp]
  congr 1
  unfold nu
  ring

theorem tau_eq_exp (q L : ℝ) (n : ℕ) :
    tau q L n = Real.exp (-L * (delta q + alpha q * (n : ℝ) ^ 2)) := by
  rw [tau_eq_rpow_delta, d_rpow_eq_exp]
  congr 1
  unfold alpha
  ring

theorem eta_eq_exp (q L : ℝ) (n : ℕ) :
    eta q L n = Real.exp (-L * (M q + E q + 5 * alpha q * (n : ℝ) ^ 2)) := by
  rw [eta, etaStar, d_rpow_eq_exp, ← Real.exp_add]
  congr 1
  rw [← rho_mul_E]
  ring

theorem R_div_R_eq_exp (L : ℝ) (k n : ℕ) :
    R L k / R L n = Real.exp (-L * ((k : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
  unfold R
  rw [← Real.exp_sub]
  congr 1
  ring

theorem d_div_d_eq_exp (q L : ℝ) (k n : ℕ) :
    d q L k / d q L n = Real.exp (-rho q * L * ((k : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
  rw [d_eq_exp, d_eq_exp, ← Real.exp_sub]
  congr 1
  ring

theorem tau_div_tau_eq_exp (q L : ℝ) (k n : ℕ) :
    tau q L k / tau q L n = Real.exp (-alpha q * L * ((k : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
  rw [tau_eq_exp, tau_eq_exp, ← Real.exp_sub]
  congr 1
  ring

theorem radialRatio_eq_exp (L : ℝ) (n : ℕ) :
    radialRatio L n = Real.exp (-L * (2 * (n : ℝ) + 1)) := by
  rw [radialRatio, R_div_R_eq_exp]
  congr 1
  push_cast
  ring

theorem sigma_eq_exp (q L : ℝ) (n : ℕ) :
    sigma q L n = Real.exp (-rho q * L * (2 * (n : ℝ) + 1)) := by
  rw [sigma, d_div_d_eq_exp]
  congr 1
  push_cast
  ring

theorem sigma_eq_radialRatio_rpow (q L : ℝ) (n : ℕ) :
    sigma q L n = radialRatio L n ^ rho q := by
  rw [sigma_eq_exp, radialRatio_eq_exp, ← Real.exp_mul]
  congr 1
  ring

theorem timeRatio_eq_radialRatio_rpow (q L : ℝ) (n : ℕ) :
    timeRatio q L n = radialRatio L n ^ alpha q := by
  rw [timeRatio, tau_div_tau_eq_exp, radialRatio_eq_exp, ← Real.exp_mul]
  congr 1
  push_cast
  ring

theorem Gamma_succ_div_Gamma (q L : ℝ) (n : ℕ) :
    Gamma q L (n + 1) / Gamma q L n = sigma q L n ^ beta q := by
  unfold Gamma sigma
  rw [Real.div_rpow (d_pos q L _).le (d_pos q L _).le]

theorem positionRatio_eq_rpow (hq : 3 ≤ q) (L : ℝ) (n : ℕ) :
    positionRatio q L n = h L * R L n ^ (2 * alpha q) := by
  unfold positionRatio d
  rw [mul_div_assoc, ← Real.rpow_sub_one (ne_of_gt (R_pos L n))]
  rw [rho_eq_one_add_two_alpha hq]
  congr 2
  ring

theorem positionRatio_eq_exp (hq : 3 ≤ q) (L : ℝ) (n : ℕ) :
    positionRatio q L n = Real.exp (-L * (1 + 2 * alpha q * (n : ℝ) ^ 2)) := by
  rw [positionRatio_eq_rpow hq, h, R, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

theorem D_eq_one_sub_radialRatio_div (q L : ℝ) (n : ℕ) :
    D q L n = (1 - radialRatio L n) / positionRatio q L n := by
  have hR := ne_of_gt (R_pos L n)
  have hd := ne_of_gt (d_pos q L n)
  unfold D radialRatio positionRatio
  field_simp

theorem radialRatio_lt_one (hL : 0 < L) (n : ℕ) : radialRatio L n < 1 := by
  rw [radialRatio_eq_exp, Real.exp_lt_one_iff]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

theorem D_pos (hL : 0 < L) (q : ℝ) (n : ℕ) : 0 < D q L n := by
  rw [D_eq_one_sub_radialRatio_div]
  exact div_pos (sub_pos.mpr (radialRatio_lt_one hL n)) (positionRatio_pos q L n)

theorem epsilon_pos (hL : 0 < L) (q : ℝ) (n : ℕ) : 0 < epsilon q L n := by
  exact mul_pos (Real.rpow_pos_of_pos (sigma_pos q L n) _) (zpow_pos (D_pos hL q n) _)

theorem log_sigma (q L : ℝ) (n : ℕ) :
    Real.log (sigma q L n) = -rho q * L * (2 * (n : ℝ) + 1) := by
  rw [sigma_eq_exp, Real.log_exp]

/-- The exact logarithmic distance formula in the proof of Lemma 3.1. -/
theorem log_D (hq : 3 ≤ q) (hL : 0 < L) (n : ℕ) :
    Real.log (D q L n) =
      L + 2 * alpha q * L * (n : ℝ) ^ 2 + Real.log (1 - radialRatio L n) := by
  rw [D_eq_one_sub_radialRatio_div,
    Real.log_div (ne_of_gt (sub_pos.mpr (radialRatio_lt_one hL n)))
      (ne_of_gt (positionRatio_pos q L n)),
    positionRatio_eq_exp hq, Real.log_exp]
  ring

theorem ell_eq_log_sigma_log_D (hL : 0 < L) (q : ℝ) (n : ℕ) :
    ell q L n = -2 * beta q * Real.log (sigma q L n) + 4 * Real.log (D q L n) := by
  rw [ell, Real.log_div one_ne_zero (ne_of_gt (epsilon_pos hL q n)), Real.log_one,
    epsilon, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (sigma_pos q L n) _))
      (ne_of_gt (zpow_pos (D_pos hL q n) _)),
    Real.log_rpow (sigma_pos q L n), Real.log_zpow]
  norm_num
  ring

/-- The first equality of (3.4), retaining the exact factor `1−qₙ`. -/
theorem ell_eq (hq : 3 ≤ q) (hL : 0 < L) (n : ℕ) :
    ell q L n = L * (4 + 8 * alpha q * (n : ℝ) ^ 2 + 2 * nu q * (2 * (n : ℝ) + 1)) +
      4 * Real.log (1 - radialRatio L n) := by
  rw [ell_eq_log_sigma_log_D hL, log_sigma, log_D hq hL]
  unfold nu
  ring

/-- The physical disk radius expressed in the form used for norm summability. -/
theorem a_eq_etaStar_mul_rpow (q L : ℝ) (n : ℕ) :
    a q L n = etaStar q L * d q L n ^ (1 + E q) := by
  rw [Real.rpow_add (d_pos q L n), Real.rpow_one]
  unfold a eta
  ring

/-- The integrability power is exactly κq, as required before (3.2). -/
theorem Gamma_rpow_mul_a_rpow (q L : ℝ) (n : ℕ) :
    Gamma q L n ^ q * a q L n ^ (-2 * (q - 1)) =
      etaStar q L ^ (-2 * (q - 1)) * d q L n ^ kappa q := by
  rw [Gamma, a_eq_etaStar_mul_rpow,
    Real.mul_rpow (etaStar_pos q L).le (Real.rpow_pos_of_pos (d_pos q L n) _).le,
    ← Real.rpow_mul (d_pos q L n).le, ← Real.rpow_mul (d_pos q L n).le]
  rw [mul_left_comm, ← Real.rpow_add (d_pos q L n)]
  congr 2
  unfold kappa
  ring

/-- The elementary integer inequality used in the uniform tail argument. -/
theorem sq_add_sub_sq_ge (m j : ℕ) :
    (j : ℝ) ≤ ((m + j : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
  have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    cases j with
    | zero => norm_num
    | succ j =>
      have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      push_cast
      nlinarith [sq_nonneg (j : ℝ)]
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  push_cast
  nlinarith [mul_nonneg hm0 hj0]

/-- Each term of the tail is dominated by one common geometric ratio. -/
theorem d_rpow_add_le_geometric (hq : 3 ≤ q) (hL : 0 < L) {r : ℝ} (hr : 0 < r)
    (m j : ℕ) :
    d q L (m + j) ^ r ≤ d q L m ^ r * Real.exp (-rho q * L * r) ^ j := by
  rw [d_rpow_eq_exp, d_rpow_eq_exp,
    ← Real.rpow_natCast (Real.exp (-rho q * L * r)) j, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc : 0 ≤ rho q * L * r := (mul_pos (mul_pos (rho_pos hq) hL) hr).le
  have hs := sq_add_sub_sq_ge m j
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hs)]

theorem geometric_ratio_lt_one (hq : 3 ≤ q) (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Real.exp (-rho q * L * r) < 1 := by
  rw [Real.exp_lt_one_iff]
  have := mul_pos (mul_pos (rho_pos hq) hL) hr
  nlinarith

theorem summable_d_rpow_tail (hq : 3 ≤ q) (hL : 0 < L) {r : ℝ} (hr : 0 < r)
    (m : ℕ) : Summable (fun j : ℕ => d q L (m + j) ^ r) := by
  have hg := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (geometric_ratio_lt_one hq hL hr)).mul_left (d q L m ^ r)
  exact Summable.of_nonneg_of_le
    (fun j => (Real.rpow_pos_of_pos (d_pos q L _) _).le)
    (d_rpow_add_le_geometric hq hL hr m) hg

/-- Equation (3.3), with the tail n ≥ m written as n = m+j. -/
theorem d_rpow_tail_le (hq : 3 ≤ q) (hL : 0 < L) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (∑' j : ℕ, d q L (m + j) ^ r) ≤
      d q L m ^ r / (1 - Real.exp (-rho q * L * r)) := by
  have hs := summable_d_rpow_tail hq hL hr m
  have hg := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (geometric_ratio_lt_one hq hL hr)).mul_left (d q L m ^ r)
  calc
    (∑' j : ℕ, d q L (m + j) ^ r) ≤
        ∑' j : ℕ, d q L m ^ r * Real.exp (-rho q * L * r) ^ j :=
      hs.tsum_le_tsum (d_rpow_add_le_geometric hq hL hr m) hg
    _ = d q L m ^ r / (1 - Real.exp (-rho q * L * r)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
        (geometric_ratio_lt_one hq hL hr), div_eq_mul_inv]

theorem summable_d_rpow (hq : 3 ≤ q) (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ => d q L n ^ r) := by
  simpa using summable_d_rpow_tail hq hL hr 0

/-- Finiteness of the circulation series in (3.2). -/
theorem summable_Gamma (hq : 3 ≤ q) (hL : 0 < L) : Summable (Gamma q L) := by
  exact summable_d_rpow hq hL (beta_pos hq)

/-- Finiteness of the residual integrability series in (3.2). -/
theorem summable_d_kappa (hq : 3 ≤ q) (hL : 0 < L) :
    Summable (fun n : ℕ => d q L n ^ kappa q) :=
  summable_d_rpow hq hL (kappa_pos hq)

/-- Summability of the disk contributions to the q-th power of the norm. -/
theorem summable_Gamma_rpow_mul_a_rpow (hq : 3 ≤ q) (hL : 0 < L) :
    Summable (fun n : ℕ => Gamma q L n ^ q * a q L n ^ (-2 * (q - 1))) := by
  simp_rw [Gamma_rpow_mul_a_rpow]
  exact (summable_d_kappa hq hL).mul_left _

end EulerLean.Scales
