import EulerLean.Foundation.KernelSecondOperator
import EulerLean.Foundation.KernelEstimates

/-!
# Actual second-kernel operator differences

Source: the self-interaction cancellation in Lemma 4.2, PDF pp.31--32.
The reciprocal-cube formula for the genuine second derivative gives a
6/d^4 Lipschitz bound whenever BOTH arguments have norm at least d>0.
No derivative bound is assumed. This algebraic estimate also works when
an intervening segment approaches the pole; it is therefore sufficient
for the source's separated convex source neighborhood.

The operators are the previously identified full real derivatives of
KernelGradient.gradient away from zero. This module makes no assertion
about transported densities, time derivatives or joint exterior smoothness.
-/

noncomputable section
namespace EulerLean.KernelSecondDifference
open Filter KernelGradient KernelSecondOperator

/-- The full second operator equals the actual iterated real derivative
of the original physical kernel at every nonzero argument. -/
theorem fderiv_fderiv_kernel {x : Plane} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ kernel) x = secondOperator x := by
  have hh : HasFDerivAt (fderiv ℝ kernel) (secondOperator x) x := by
    apply (KernelSecondOperator.hasFDerivAt_gradient hx).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with z hz
    rw [KernelGradient.fderiv_kernel hz]
  exact hh.fderiv

theorem norm_cube_sub_le {a b : Plane} {r : ℝ} (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a^3-b^3‖ ≤ ‖a-b‖ * (3*r^2) := by
  have he : a^3-b^3 = (a-b)*(a^2+a*b+b^2) := by ring
  rw [he, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖a^2+a*b‖+‖b^2‖ := norm_add_le _ _
    _ ≤ (‖a^2‖+‖a*b‖)+‖b^2‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = (‖a‖^2+‖a‖*‖b‖)+‖b‖^2 := by rw [norm_pow,norm_mul,norm_pow]
    _ ≤ (r^2+r*r)+r^2 := by gcongr
    _ = _ := by ring

theorem norm_secondOperator_sub_le {d : ℝ} (hd : 0 < d) {x y : Plane}
    (hx : d ≤ ‖x‖) (hy : d ≤ ‖y‖) :
    ‖secondOperator x-secondOperator y‖ ≤ (6/d^4)*‖x-y‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hd.trans_le hx)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hd.trans_le hy)
  have hix : ‖(star x)⁻¹‖ ≤ d⁻¹ := by
    rw [norm_inv,norm_star]
    exact inv_anti₀ hd hx
  have hiy : ‖(star y)⁻¹‖ ≤ d⁻¹ := by
    rw [norm_inv,norm_star]
    exact inv_anti₀ hd hy
  have hid : ‖(star x)⁻¹-(star y)⁻¹‖ ≤ ‖x-y‖/d^2 := by
    rw [← dist_eq_norm,dist_inv_inv₀ (star_ne_zero.mpr hx0) (star_ne_zero.mpr hy0),
      dist_eq_norm, ← star_sub,norm_star,norm_star,norm_star]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd)
      (by simpa only [pow_two] using mul_le_mul hx hy hd.le (norm_nonneg x))
  have hc := norm_cube_sub_le (inv_nonneg.mpr hd.le) hix hiy
  have he : secondOperator x-secondOperator y =
      antiLinearMap.comp (antiLinear (2*Complex.I*
        ((star x)⁻¹^3-(star y)⁻¹^3))) := by
    ext v w
    simp only [sub_apply,secondOperator_apply,
      ContinuousLinearMap.comp_apply,antiLinearMap_apply,antiLinear_apply]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  rw [he]
  calc
    _ ≤ ‖antiLinearMap‖*‖antiLinear (2*Complex.I*((star x)⁻¹^3-(star y)⁻¹^3))‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*‖antiLinear (2*Complex.I*((star x)⁻¹^3-(star y)⁻¹^3))‖ :=
      mul_le_mul_of_nonneg_right norm_antiLinearMap_le_one (norm_nonneg _)
    _ = 2*‖(star x)⁻¹^3-(star y)⁻¹^3‖ := by
      norm_num [norm_antiLinear,norm_mul]
    _ ≤ 2*(‖(star x)⁻¹-(star y)⁻¹‖*(3*(d⁻¹)^2)) := by gcongr
    _ ≤ 2*((‖x-y‖/d^2)*(3*(d⁻¹)^2)) := by gcongr
    _ = _ := by field_simp; ring

end EulerLean.KernelSecondDifference
