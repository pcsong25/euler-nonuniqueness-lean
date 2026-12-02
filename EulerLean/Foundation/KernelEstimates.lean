import EulerLean.Foundation.KernelIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact kernel difference estimate

Source: the kernel assumptions in Lemma6.2, PDF p.64, and the fixed-annulus
Lipschitz comparison in Proposition2.2, p.15. This uses the actual normalized
kernel and excludes its singular argument wherever division is used.
-/

namespace EulerLean

theorem kernel_sub_eq {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    kernel x - kernel y = Complex.I * star (y - x) / (star x * star y) := by
  rw [kernel_eq_I_div_conj, kernel_eq_I_div_conj, star_sub]
  have hx0 := star_ne_zero.mpr hx
  have hy0 := star_ne_zero.mpr hy
  field_simp

/-- The exact modulus identity quoted in the source's Yudovich input. -/
theorem norm_kernel_sub {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖kernel x - kernel y‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
  rw [kernel_sub_eq hx hy, norm_div, norm_mul, norm_mul]
  simp only [Complex.norm_I, norm_star, one_mul, norm_sub_rev]

/-- A genuine Lipschitz bound on the complement of any positive-radius ball. -/
theorem norm_kernel_sub_le {r : ℝ} (hr : 0 < r) {x y : Plane}
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖kernel x - kernel y‖ ≤ ‖x - y‖ / r ^ 2 := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hr.trans_le hx)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hr.trans_le hy)
  rw [norm_kernel_sub hx0 hy0]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hr)
  have h := mul_le_mul hx hy hr.le (norm_nonneg x)
  simpa only [pow_two] using h

theorem norm_kernel_sub_le_of_one_le {x y : Plane} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖kernel x - kernel y‖ ≤ ‖x - y‖ := by
  simpa only [one_pow, div_one] using norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1) hx hy

end EulerLean
