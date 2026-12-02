/-
Actual principal square-root binomial series for source PDF84 area inversion.
Primary complex Taylor summation identifies the real binomial coefficients
with sqrt(1+2z); the area equation and uniqueness of the small root are proved.
No Fourier/Wiener inverse or low-mode chart is assumed here.
-/
import EulerLean.Patch.AreaInverseCoefficients
import Mathlib.Analysis.Analytic.Binomial

noncomputable section
namespace EulerLean.Patch.AreaInverseScalar
open AreaInverseCoefficients

theorem coefficient_eq_choose (n : ℕ) :
    coefficient n = Ring.choose (1/2 : ℂ) n * (2 : ℂ)^n := by
  unfold coefficient
  congr 1
  have h := Ring.map_choose (algebraMap ℝ ℂ) (1/2 : ℝ) n
  simpa using h

theorem sqrt_hasSum {z : ℂ} (hz : ‖z‖ < 1/2) :
    HasSum (fun n : ℕ => coefficient n * z^n) ((1+2*z) ^ (1/2 : ℂ)) := by
  have hb : (2*z : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right, norm_mul]
    norm_num
    linarith only [hz]
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1/2 : ℂ))).hasSum hb
  simp only [zero_add, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  apply h.congr_fun
  intro n
  rw [coefficient_eq_choose, mul_pow]
  ring

theorem remainder_hasSum {z : ℂ} (hz : ‖z‖ < 1/2) :
    HasSum (fun n : ℕ => coefficient (n+2) * z^(n+2))
      ((1+2*z) ^ (1/2 : ℂ) - 1 - z) := by
  apply (hasSum_nat_add_iff (f := fun n : ℕ => coefficient n*z^n) 2).mpr
  have hp : (∑ i ∈ Finset.range 2, coefficient i*z^i) = 1+z := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coefficient_zero, coefficient_one,
      pow_zero, pow_one, one_mul, zero_add]
  rw [hp, show (1+2*z) ^ (1/2 : ℂ) - 1 - z + (1+z) = (1+2*z) ^ (1/2 : ℂ) by ring]
  exact sqrt_hasSum hz


theorem root_equation (z : ℂ) :
    ((1+2*z) ^ (1/2 : ℂ) - 1) + (1/2 : ℂ)*((1+2*z) ^ (1/2 : ℂ) - 1)^2 = z := by
  have h : ((1+2*z) ^ (1/2 : ℂ))^2 = 1+2*z := by
    simpa only [one_div, Nat.cast_ofNat] using Complex.cpow_nat_inv_pow (1+2*z) (n := 2) (by norm_num)
  linear_combination (1/2 : ℂ)*h

theorem of_small_root {r z : ℂ} (hr : ‖r‖ < 1)
    (he : r + (1/2 : ℂ)*r^2 = z) : (1+2*z) ^ (1/2 : ℂ) - 1 = r := by
  have hp : 0 < (1+r).re := by
    have hbound := Complex.abs_re_le_norm r
    have hlo := neg_abs_le r.re
    simp only [Complex.add_re, Complex.one_re]
    linarith only [hbound,hlo,hr]
  have heq : 1+2*z = (1+r)^2 := by linear_combination (-2 : ℂ)*he
  rw [heq]
  have h := Complex.sq_cpow_two_inv hp
  simpa only [one_div, add_sub_cancel_left] using congrArg (fun w : ℂ => w-1) h

end EulerLean.Patch.AreaInverseScalar
