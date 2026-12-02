import EulerLean.Patch.AdaptedDerivativeBounds
import EulerLean.Foundation.KernelEstimates
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The actual symmetrized adapted-moment correction kernel

Source: PDF page 79, following (7.6). The factor 1/2 covers all three
terms, including both subtracted point velocities. The far-radius estimate
uses the exact physical kernel difference. For comparable radii a genuine
convex mean-value estimate on the first derivative cancels the diagonal.
The integer parameter k below represents nu-1; k=23 gives nu=24.
This is a pointwise kernel estimate, not a transported moment or support law.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedSelfMomentKernel

open Set AdaptedDerivativeBounds

/-- Literal source kernel: the half factor covers ALL three terms. -/
def symmetricKernel (F : Plane → ℝ) (y z : Plane) : ℝ :=
  (1 / 2 : ℝ) * ((fderiv ℝ F y - fderiv ℝ F z) (kernel (y - z)) -
    fderiv ℝ F y (kernel y) - fderiv ℝ F z (kernel z))

theorem symmetricKernel_swap (F : Plane → ℝ) (y z : Plane) :
    symmetricKernel F y z = symmetricKernel F z y := by
  have hzy : z - y = -(y - z) := by abel
  simp only [symmetricKernel, hzy, kernel_neg, map_neg, _root_.sub_apply]
  ring

/-- Twice the literal kernel has the exact three-term far-radius form. -/
theorem twice_symmetricKernel (F : Plane → ℝ) (y z : Plane) :
    2 * symmetricKernel F y z =
      fderiv ℝ F y (kernel (y - z) - kernel y) -
      fderiv ℝ F z (kernel (y - z)) - fderiv ℝ F z (kernel z) := by
  simp only [symmetricKernel, map_sub, _root_.sub_apply]
  ring

/-- The vanishing derivative power cancels the actual point-kernel
singularity, including the literal value at the origin. -/
theorem abs_apply_kernel_le {A : Plane →L[ℝ] ℝ} {x : Plane} {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hA : ‖A‖ ≤ C * ‖x‖ ^ (k + 1)) :
    |A (kernel x)| ≤ C * ‖x‖ ^ k := by
  by_cases hx : x = 0
  · subst x
    simp only [kernel_zero, map_zero, abs_zero, norm_zero]
    positivity
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc
    |A (kernel x)| ≤ ‖A‖ * ‖kernel x‖ := by simpa only [Real.norm_eq_abs] using A.le_opNorm (kernel x)
    _ ≤ (C * ‖x‖ ^ (k + 1)) * ‖x‖⁻¹ := by rw [norm_kernel]; gcongr
    _ = C * ‖x‖ ^ k := by rw [pow_succ]; field_simp

/-- Genuine C2 regularity and the actual Hessian bound give the first-
derivative difference estimate on the entire connecting segment. -/
theorem norm_fderiv_sub_le {F : Plane → ℝ} {C r : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x)
    (hH : ∀ x : Plane, ‖x‖ < r → ‖secondDerivative F x‖ ≤ C * ‖x‖ ^ (k + 1))
    {y z : Plane} (hy : ‖y‖ < r) (hz : ‖z‖ < r) :
    ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤
      C * max ‖y‖ ‖z‖ ^ (k + 1) * ‖y - z‖ := by
  let M := max ‖y‖ ‖z‖
  have hM : M < r := max_lt hy hz
  have hin (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) M) : ‖x‖ < r :=
    (show ‖x‖ ≤ M by simpa only [Metric.mem_closedBall, dist_zero_right] using hx).trans_lt hM
  exact (convex_closedBall (0 : Plane) M).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((hF x (hin x hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun x hx => (hH x (hin x hx)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg x)
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx) _) hC))
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right ‖y‖ ‖z‖)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_left ‖y‖ ‖z‖)

/-- The true far-radius kernel subtraction gains the smaller radius. -/
theorem abs_symmetricKernel_le_far {F : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    {y z : Plane} (hz : ‖z‖ ≤ ‖y‖ / 2)
    (hDy : ‖fderiv ℝ F y‖ ≤ C * ‖y‖ ^ (k + 2))
    (hDz : ‖fderiv ℝ F z‖ ≤ C * ‖z‖ ^ (k + 2)) :
    |symmetricKernel F y z| ≤ 3 * C * ‖z‖ * ‖y‖ ^ k := by
  by_cases hy0 : y = 0
  · subst y
    have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [norm_zero, zero_div] using hz) (norm_nonneg z))
    subst z
    simp only [symmetricKernel, sub_self, kernel_zero, map_zero, mul_zero, abs_zero]
    positivity
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hzy : ‖z‖ ≤ ‖y‖ := by linarith [norm_nonneg y]
  have hsep : ‖y‖ / 2 ≤ ‖y - z‖ := by
    have hh := norm_sub_norm_le y z
    linarith
  have hyzpos : 0 < ‖y - z‖ := (half_pos hypos).trans_le hsep
  have hk : ‖kernel (y - z)‖ ≤ 2 / ‖y‖ := by
    rw [norm_kernel]
    convert! one_div_le_one_div_of_le (half_pos hypos) hsep using 1 <;> field_simp
  have hkd : ‖kernel (y - z) - kernel y‖ ≤ 2 * ‖z‖ / ‖y‖ ^ 2 := by
    rw [norm_kernel_sub (norm_pos_iff.mp hyzpos) hy0]
    have he : y - z - y = -z := by abel
    rw [he, norm_neg]
    calc
      _ ≤ ‖z‖ / (‖y‖ ^ 2 / 2) := div_le_div_of_nonneg_left (norm_nonneg z)
        (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hsep (norm_nonneg y)])
      _ = _ := by field_simp
  have h1 : |fderiv ℝ F y (kernel (y - z) - kernel y)| ≤ 2 * C * ‖z‖ * ‖y‖ ^ k := by
    calc
      _ ≤ ‖fderiv ℝ F y‖ * ‖kernel (y - z) - kernel y‖ := by
        simpa only [Real.norm_eq_abs] using (fderiv ℝ F y).le_opNorm (kernel (y - z) - kernel y)
      _ ≤ (C * ‖y‖ ^ (k + 2)) * (2 * ‖z‖ / ‖y‖ ^ 2) :=
        mul_le_mul hDy hkd (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have hp : ‖z‖ ^ (k + 2) ≤ ‖z‖ * ‖y‖ ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzy _) (norm_nonneg z)
  have h2 : |fderiv ℝ F z (kernel (y - z))| ≤ 2 * C * ‖z‖ * ‖y‖ ^ k := by
    calc
      _ ≤ ‖fderiv ℝ F z‖ * ‖kernel (y - z)‖ := by
        simpa only [Real.norm_eq_abs] using (fderiv ℝ F z).le_opNorm (kernel (y - z))
      _ ≤ (C * (‖z‖ * ‖y‖ ^ (k + 1))) * (2 / ‖y‖) :=
        mul_le_mul (hDz.trans (mul_le_mul_of_nonneg_left hp hC)) hk (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have h3 : |fderiv ℝ F z (kernel z)| ≤ C * ‖z‖ * ‖y‖ ^ k := by
    calc
      _ ≤ C * ‖z‖ ^ (k + 1) := abs_apply_kernel_le hC (k + 1) hDz
      _ = C * ‖z‖ * ‖z‖ ^ k := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzy _) (by positivity)
  have htwice : 2 * |symmetricKernel F y z| ≤
      |fderiv ℝ F y (kernel (y - z) - kernel y)| +
        |fderiv ℝ F z (kernel (y - z))| + |fderiv ℝ F z (kernel z)| := by
    rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul, twice_symmetricKernel]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  nlinarith [show 0 ≤ C * ‖z‖ * ‖y‖ ^ k by positivity]

/-- For comparable radii the actual derivative difference cancels the
diagonal singularity; the two point terms have the required power. -/
theorem abs_symmetricKernel_le_comparable {F : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    {y z : Plane} (hzy : ‖z‖ ≤ ‖y‖) (hyz : ‖y‖ / 2 ≤ ‖z‖)
    (hDy : ‖fderiv ℝ F y‖ ≤ C * ‖y‖ ^ (k + 2))
    (hDz : ‖fderiv ℝ F z‖ ≤ C * ‖z‖ ^ (k + 2))
    (hDdiff : ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ C * ‖y‖ ^ (k + 1) * ‖y - z‖) :
    |symmetricKernel F y z| ≤ 3 * C * ‖z‖ * ‖y‖ ^ k := by
  have h1 : |(fderiv ℝ F y - fderiv ℝ F z) (kernel (y - z))| ≤ C * ‖y‖ ^ (k + 1) := by
    by_cases heq : y = z
    · subst z
      simp only [sub_self, kernel_zero, map_zero, abs_zero]
      positivity
    have hd : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    calc
      _ ≤ ‖fderiv ℝ F y - fderiv ℝ F z‖ * ‖kernel (y - z)‖ := by
        simpa only [Real.norm_eq_abs] using (fderiv ℝ F y - fderiv ℝ F z).le_opNorm (kernel (y - z))
      _ ≤ (C * ‖y‖ ^ (k + 1) * ‖y - z‖) * ‖y - z‖⁻¹ := by rw [norm_kernel]; gcongr
      _ = _ := by field_simp
  have h2 : |fderiv ℝ F y (kernel y)| ≤ C * ‖y‖ ^ (k + 1) := abs_apply_kernel_le hC (k + 1) hDy
  have h3 : |fderiv ℝ F z (kernel z)| ≤ C * ‖y‖ ^ (k + 1) :=
    (abs_apply_kernel_le hC (k + 1) hDz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzy _) hC)
  have htwice : 2 * |symmetricKernel F y z| ≤
      |(fderiv ℝ F y - fderiv ℝ F z) (kernel (y - z))| +
        |fderiv ℝ F y (kernel y)| + |fderiv ℝ F z (kernel z)| := by
    have heq : 2 * symmetricKernel F y z =
        (fderiv ℝ F y - fderiv ℝ F z) (kernel (y - z)) -
        fderiv ℝ F y (kernel y) - fderiv ℝ F z (kernel z) := by
      unfold symmetricKernel
      ring
    rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul, heq]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hp : C * ‖y‖ ^ (k + 1) ≤ 2 * C * ‖z‖ * ‖y‖ ^ k := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hyz (show 0 ≤ C * ‖y‖ ^ k by positivity)]
  linarith

/-- The source pointwise correction-kernel bound for every integer
nu=k+1, with ONE constant on the same provided C2 ball. This includes
the diagonal and either origin without excluding singular arguments. -/
theorem abs_symmetricKernel_le {F : Plane → ℝ} {C r : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x)
    (hD : ∀ x : Plane, ‖x‖ < r → ‖fderiv ℝ F x‖ ≤ C * ‖x‖ ^ (k + 2))
    (hH : ∀ x : Plane, ‖x‖ < r → ‖secondDerivative F x‖ ≤ C * ‖x‖ ^ (k + 1))
    {y z : Plane} (hy : ‖y‖ < r) (hz : ‖z‖ < r) :
    |symmetricKernel F y z| ≤ 3 * C * min ‖y‖ ‖z‖ * max ‖y‖ ‖z‖ ^ k := by
  have hordered (v w : Plane) (hv : ‖v‖ < r) (hw : ‖w‖ < r) (horder : ‖w‖ ≤ ‖v‖) :
      |symmetricKernel F v w| ≤ 3 * C * ‖w‖ * ‖v‖ ^ k := by
    by_cases hfar : ‖w‖ ≤ ‖v‖ / 2
    · exact abs_symmetricKernel_le_far hC k hfar (hD v hv) (hD w hw)
    · apply abs_symmetricKernel_le_comparable hC k horder (le_of_lt (lt_of_not_ge hfar)) (hD v hv) (hD w hw)
      simpa only [max_eq_left horder] using norm_fderiv_sub_le hC k hF hH hv hw
  rcases le_total ‖z‖ ‖y‖ with hzy | hyz
  · simpa only [min_eq_right hzy, max_eq_left hzy] using hordered y z hy hz hzy
  · rw [symmetricKernel_swap F y z]
    simpa only [min_eq_left hyz, max_eq_right hyz] using hordered z y hz hy hyz

/-- Exact nu=24 powers, using the iterated Hessian norm already supplied
by the proved adapted-correction derivative estimates. -/
theorem abs_symmetricKernel_twentyFour {F : Plane → ℝ} {C r : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x)
    (hD : ∀ x : Plane, ‖x‖ < r → ‖fderiv ℝ F x‖ ≤ C * ‖x‖ ^ 25)
    (hH : ∀ x : Plane, ‖x‖ < r → ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * ‖x‖ ^ 24)
    {y z : Plane} (hy : ‖y‖ < r) (hz : ‖z‖ < r) :
    |symmetricKernel F y z| ≤ 3 * C * min ‖y‖ ‖z‖ * max ‖y‖ ‖z‖ ^ 23 := by
  exact abs_symmetricKernel_le hC 23 hF hD
    (fun x hx => by simpa only [norm_secondDerivative_eq_iterated] using hH x hx) hy hz

end EulerLean.Patch.AdaptedSelfMomentKernel
