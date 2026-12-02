/-
Actual scalar coefficients of sqrt(1+2h)−1 in source PDF84 area inversion.
The primary generalized-binomial identity proves the recurrence and the
uniform coefficient bound. Coefficients0/1/2 are1/1/−1/2.
This scalar-series ingredient does not assert the Wiener inverse or chart.
-/
import EulerLean.Patch.WienerOrderTwoProduct
import Mathlib.RingTheory.Binomial

noncomputable section
namespace EulerLean.Patch.AreaInverseCoefficients

theorem choose_recurrence (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * Ring.choose (1/2 : ℝ) (n+1) =
      Ring.choose (1/2 : ℝ) n * ((1/2 : ℝ)-(n : ℝ)) := by
  have h := Ring.choose_smul_choose (1/2 : ℝ) (n := n+1) (k := n) (Nat.le_succ n)
  simpa only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel_left, Ring.choose_one_right] using h

theorem abs_choose_half_le_one (n : ℕ) : |Ring.choose (1/2 : ℝ) n| ≤ 1 := by
  induction n with
  | zero => simp only [Ring.choose_zero_right, abs_one, le_refl]
  | succ n ih =>
    have hp : (0 : ℝ) < n+1 := by positivity
    have hr := congrArg abs (choose_recurrence n)
    rw [abs_mul, abs_mul, Nat.cast_add, Nat.cast_one, abs_of_pos hp] at hr
    have hfactor : |(1/2 : ℝ)-(n : ℝ)| ≤ (n : ℝ)+1 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    have hb := mul_le_mul ih hfactor (abs_nonneg _) zero_le_one
    rw [one_mul] at hb
    rw [← hr] at hb
    exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_one] using hb)


def coefficient (n : ℕ) : ℂ := Complex.ofReal (Ring.choose (1/2 : ℝ) n) * (2 : ℂ)^n

theorem norm_coefficient_le (n : ℕ) : ‖coefficient n‖ ≤ (2 : ℝ)^n := by
  simp only [coefficient, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_choose_half_le_one n) (by positivity : 0 ≤ (2 : ℝ)^n)

theorem coefficient_zero : coefficient 0 = 1 := by
  simp only [coefficient, Ring.choose_zero_right, Complex.ofReal_one, pow_zero, mul_one]

theorem coefficient_one : coefficient 1 = 1 := by
  norm_num [coefficient, Ring.choose_one_right]


theorem coefficient_two : coefficient 2 = -(1/2 : ℂ) := by
  have h := choose_recurrence 1
  norm_num only [Nat.cast_one, Ring.choose_one_right] at h
  have hc : Ring.choose (1/2 : ℝ) 2 = -(1/8 : ℝ) := by linarith only [h]
  norm_num [coefficient, hc]

end EulerLean.Patch.AreaInverseCoefficients
