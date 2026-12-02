import EulerLean.Foundation.KernelEstimates
import Mathlib.Tactic.Positivity

/-!
# Exact neutral-pair kernel cancellation

Source: Proposition2.2, PDF p.15, the second and first differences underlying
(2.14). These identities apply to the actual normalized Biot–Savart kernel.
Every divided argument is explicitly nonzero. No trajectory or asymptotic
estimate is assumed here.
-/

namespace EulerLean

/-- Exact second difference, displaying the two powers of the pair vector. -/
theorem kernel_second_difference_eq {x d : Plane}
    (hx : x ≠ 0) (hp : x + d ≠ 0) (hm : x - d ≠ 0) :
    kernel (x + d) - 2 * kernel x + kernel (x - d) =
      2 * Complex.I * (star d) ^ 2 / (star x * star (x + d) * star (x - d)) := by
  simp only [kernel_eq_I_div_conj, star_add, star_sub]
  have hx0 := star_ne_zero.mpr hx
  have hp0 : star x + star d ≠ 0 := by simpa only [← star_add] using star_ne_zero.mpr hp
  have hm0 : star x - star d ≠ 0 := by simpa only [← star_sub] using star_ne_zero.mpr hm
  field_simp
  ring

/-- Exact norm of the neutral companion's second difference. -/
theorem norm_kernel_second_difference {x d : Plane}
    (hx : x ≠ 0) (hp : x + d ≠ 0) (hm : x - d ≠ 0) :
    ‖kernel (x + d) - 2 * kernel x + kernel (x - d)‖ =
      2 * ‖d‖ ^ 2 / (‖x‖ * ‖x + d‖ * ‖x - d‖) := by
  rw [kernel_second_difference_eq hx hp hm]
  simp only [norm_div, norm_mul, norm_pow, norm_star, Complex.norm_I, mul_one]
  norm_num

/-- Cubic spatial decay follows directly from exact neutral cancellation. -/
theorem norm_kernel_second_difference_le {r : ℝ} (hr : 0 < r) {x d : Plane}
    (hx : r ≤ ‖x‖) (hp : r ≤ ‖x + d‖) (hm : r ≤ ‖x - d‖) :
    ‖kernel (x + d) - 2 * kernel x + kernel (x - d)‖ ≤ 2 * ‖d‖ ^ 2 / r ^ 3 := by
  rw [norm_kernel_second_difference (norm_pos_iff.mp (hr.trans_le hx))
    (norm_pos_iff.mp (hr.trans_le hp)) (norm_pos_iff.mp (hr.trans_le hm))]
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos hr 3)
  calc
    r ^ 3 = (r * r) * r := by ring
    _ ≤ (‖x‖ * ‖x + d‖) * ‖x - d‖ :=
      mul_le_mul (mul_le_mul hx hp hr.le (norm_nonneg x)) hm hr.le
        (mul_nonneg (norm_nonneg x) (norm_nonneg (x + d)))

/-- First-difference bound used for the neutral-pair midpoint correction. -/
theorem norm_kernel_symmetric_difference_le {r : ℝ} (hr : 0 < r) {x d : Plane}
    (hp : r ≤ ‖x + d‖) (hm : r ≤ ‖x - d‖) :
    ‖kernel (x + d) - kernel (x - d)‖ ≤ 2 * ‖d‖ / r ^ 2 := by
  have h := norm_kernel_sub_le hr hp hm
  have heq : x + d - (x - d) = (2 : ℂ) * d := by ring
  rw [heq, norm_mul] at h
  norm_num at h ⊢
  exact h

end EulerLean
