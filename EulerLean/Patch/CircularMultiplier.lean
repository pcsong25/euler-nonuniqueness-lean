import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The source circular multiplier on actual weighted coefficient sequences

Source: PDF pages26 and83. The weights are exactly
(1+|m|)^k exp(rho*|m|), and the diagonal multiplier is
-I*epsilon*(m-sign m). Actual summability of these weighted coefficient
norms is retained before the infinite sums are used as finite norms.
The explicit inverse gains one weighted derivative, with constant4 in
the displayed sum of the order1 and order2 norms. Its diagonal evolution
preserves every such weighted norm.

These are algebraic and analytic properties of the EXPLICIT multiplier.
The identification with the actual linearized contour kernel, logarithmic
circle Fourier coefficients, low-mode chart and nonlinear contour
equation are separate obligations. No contour dynamics is assumed here.
-/

noncomputable section
namespace EulerLean.Patch.CircularMultiplier

open Complex
open scoped Topology

def weight (ρ : ℝ) (k : ℕ) (m : ℤ) : ℝ :=
  (1 + |(m : ℝ)|) ^ k * Real.exp (ρ * |(m : ℝ)|)

def wienerNorm (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ) : ℝ :=
  ∑' m : ℤ, weight ρ k m * ‖f m‖

def frequency (ε : ℝ) (m : ℤ) : ℂ :=
  -Complex.I * (ε : ℂ) * (((m : ℝ) - (m.sign : ℝ)) : ℂ)

def diagonal (ε : ℝ) (f : ℤ → ℂ) (m : ℤ) : ℂ := frequency ε m * f m

def inverse (ε : ℝ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  if 2 ≤ |(m : ℝ)| then f m / frequency ε m else 0

def evolution (ε t : ℝ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  Complex.exp ((t : ℂ) * frequency ε m) * f m

theorem weight_pos (ρ : ℝ) (k : ℕ) (m : ℤ) : 0 < weight ρ k m := by
  unfold weight
  positivity

theorem abs_frequency_factor {m : ℤ} (hm : 2 ≤ |(m : ℝ)|) :
    |(m : ℝ) - (m.sign : ℝ)| = |(m : ℝ)| - 1 := by
  by_cases hp : 0 ≤ m
  · have hmr : 0 ≤ (m : ℝ) := by exact_mod_cast hp
    have hm2 : (2 : ℝ) ≤ m := by simpa only [abs_of_nonneg hmr] using hm
    have hmp : 0 < m := by exact_mod_cast (by linarith only [hm2] : (0 : ℝ) < m)
    rw [Int.sign_eq_one_of_pos hmp, Int.cast_one, abs_of_nonneg hmr,
      abs_of_nonneg (by linarith only [hm2] : 0 ≤ (m : ℝ) - 1)]
  · have hmn : m < 0 := lt_of_not_ge hp
    have hmr : (m : ℝ) < 0 := by exact_mod_cast hmn
    have hm2 : (m : ℝ) ≤ -2 := by rw [abs_of_neg hmr] at hm; linarith only [hm]
    rw [Int.sign_eq_neg_one_of_neg hmn, Int.cast_neg, Int.cast_one,
      abs_of_neg hmr, abs_of_neg (by linarith only [hm2] : (m : ℝ) - -1 < 0)]
    ring

theorem frequency_re (ε : ℝ) (m : ℤ) : (frequency ε m).re = 0 := by
  simp [frequency, Complex.mul_re, Complex.mul_im]

theorem norm_frequency {ε : ℝ} (hε : ε ^ 2 = 1) {m : ℤ} (hm : 2 ≤ |(m : ℝ)|) :
    ‖frequency ε m‖ = |(m : ℝ)| - 1 := by
  have he : |ε| = 1 := by
    rcases sq_eq_one_iff.mp hε with h | h <;> rw [h] <;> norm_num
  simp only [frequency, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, he, one_mul]
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using abs_frequency_factor hm

theorem frequency_ne_zero {ε : ℝ} (hε : ε ^ 2 = 1) {m : ℤ} (hm : 2 ≤ |(m : ℝ)|) :
    frequency ε m ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_frequency hε hm]
  linarith only [hm]

theorem frequency_zero_of_low (ε : ℝ) {m : ℤ} (hm : |(m : ℝ)| < 2) :
    frequency ε m = 0 := by
  have hml : (-2 : ℤ) < m := by exact_mod_cast (abs_lt.mp hm).1
  have hmu : m < (2 : ℤ) := by exact_mod_cast (abs_lt.mp hm).2
  have hc : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num [frequency]

theorem diagonal_inverse {ε : ℝ} (hε : ε ^ 2 = 1) {f : ℤ → ℂ}
    (hlow : ∀ m : ℤ, |(m : ℝ)| < 2 → f m = 0) : diagonal ε (inverse ε f) = f := by
  funext m
  by_cases hm : 2 ≤ |(m : ℝ)|
  · simp only [diagonal, inverse, if_pos hm]
    exact mul_div_cancel₀ _ (frequency_ne_zero hε hm)
  · simp only [diagonal, inverse, if_neg hm, mul_zero, hlow m (lt_of_not_ge hm)]

theorem inverse_one_bound {ε : ℝ} (hε : ε ^ 2 = 1) (ρ : ℝ) (f : ℤ → ℂ) (m : ℤ) :
    weight ρ 1 m * ‖inverse ε f m‖ ≤ weight ρ 1 m * ‖f m‖ := by
  by_cases hm : 2 ≤ |(m : ℝ)|
  · simp only [inverse, if_pos hm, norm_div, norm_frequency hε hm]
    exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by linarith only [hm]))
      (weight_pos ρ 1 m).le
  · simp only [inverse, if_neg hm, norm_zero, mul_zero]
    exact mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _)

theorem inverse_two_bound {ε : ℝ} (hε : ε ^ 2 = 1) (ρ : ℝ) (f : ℤ → ℂ) (m : ℤ) :
    weight ρ 2 m * ‖inverse ε f m‖ ≤ 3 * (weight ρ 1 m * ‖f m‖) := by
  by_cases hm : 2 ≤ |(m : ℝ)|
  · have hd : 0 < |(m : ℝ)| - 1 := by linarith only [hm]
    have hr : (1 + |(m : ℝ)|) ^ 2 / (|(m : ℝ)| - 1) ≤ 3 * (1 + |(m : ℝ)|) := by
      apply (div_le_iff₀ hd).mpr
      have hh := mul_nonneg (by linarith only [hm] : 0 ≤ 2 * |(m : ℝ)| - 4)
        (by positivity : 0 ≤ 1 + |(m : ℝ)|)
      nlinarith only [hh]
    simp only [inverse, if_pos hm, norm_div, norm_frequency hε hm, weight, pow_one]
    calc
      _ = ((1 + |(m : ℝ)|) ^ 2 / (|(m : ℝ)| - 1)) *
          (Real.exp (ρ * |(m : ℝ)|) * ‖f m‖) := by ring
      _ ≤ (3 * (1 + |(m : ℝ)|)) * (Real.exp (ρ * |(m : ℝ)|) * ‖f m‖) :=
        mul_le_mul_of_nonneg_right hr (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = _ := by ring
  · simp only [inverse, if_neg hm, norm_zero, mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))

theorem inverse_gain {ε ρ : ℝ} (hε : ε ^ 2 = 1) (f : ℤ → ℂ)
    (hf : Summable (fun m : ℤ => weight ρ 1 m * ‖f m‖)) :
    Summable (fun m : ℤ => weight ρ 1 m * ‖inverse ε f m‖) ∧
      Summable (fun m : ℤ => weight ρ 2 m * ‖inverse ε f m‖) ∧
      wienerNorm ρ 1 (inverse ε f) + wienerNorm ρ 2 (inverse ε f) ≤ 4 * wienerNorm ρ 1 f := by
  have h1 : Summable (fun m : ℤ => weight ρ 1 m * ‖inverse ε f m‖) :=
    hf.of_nonneg_of_le (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
      (inverse_one_bound hε ρ f)
  have h2 : Summable (fun m : ℤ => weight ρ 2 m * ‖inverse ε f m‖) :=
    (hf.mul_left 3).of_nonneg_of_le (fun m => mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
      (inverse_two_bound hε ρ f)
  have hb1 := Summable.tsum_le_tsum (inverse_one_bound hε ρ f) h1 hf
  have hb2 := Summable.tsum_le_tsum (inverse_two_bound hε ρ f) h2 (hf.mul_left 3)
  rw [tsum_mul_left] at hb2
  exact ⟨h1, h2, by dsimp only [wienerNorm]; linarith only [hb1, hb2]⟩

theorem norm_evolution (ε t : ℝ) (f : ℤ → ℂ) (m : ℤ) :
    ‖evolution ε t f m‖ = ‖f m‖ := by
  simp only [evolution, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, frequency_re, mul_zero, zero_mul,
    sub_zero, Real.exp_zero, one_mul]

theorem evolution_isometry (ε t ρ : ℝ) (k : ℕ) (f : ℤ → ℂ)
    (hf : Summable (fun m : ℤ => weight ρ k m * ‖f m‖)) :
    Summable (fun m : ℤ => weight ρ k m * ‖evolution ε t f m‖) ∧
      wienerNorm ρ k (evolution ε t f) = wienerNorm ρ k f := by
  refine ⟨?_, ?_⟩
  · simpa only [norm_evolution] using hf
  · unfold wienerNorm
    exact tsum_congr (fun m => by rw [norm_evolution])

end EulerLean.Patch.CircularMultiplier
