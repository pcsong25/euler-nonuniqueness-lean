import EulerLean.Foundation.KernelGradient

/-!
# Actual third directional derivatives of the physical kernel

Source: Proposition 2.4, (2.18), PDF pp.17–18. Every derivative in this
module is the real Fréchet derivative of the actual normalized kernel.
-/

noncomputable section

namespace EulerLean.KernelGradient

open Filter
open scoped Topology

theorem hasFDerivAt_conj_comp {f : ℂ → ℂ} {x c : Plane}
    (h : HasDerivAt f c (star x)) :
    HasFDerivAt (fun z : Plane => f (star z)) (antiLinear c) x := by
  have hd := (h.hasFDerivAt.restrictScalars ℝ).comp x
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := x))
  convert! hd using 1
  ext v
  change c * star v = star v * c
  ring

theorem hasDerivAt_const_div_sq (c : Plane) {z : Plane} (hz : z ≠ 0) :
    HasDerivAt (fun w : Plane => c / w ^ 2) (-2 * c / z ^ 3) z := by
  have h := (((hasDerivAt_id z).pow 2).inv (pow_ne_zero 2 hz)).const_mul c
  convert! h using 1
  norm_num only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one]
  field_simp

theorem hasDerivAt_const_div_cube (c : Plane) {z : Plane} (hz : z ≠ 0) :
    HasDerivAt (fun w : Plane => c / w ^ 3) (-3 * c / z ^ 4) z := by
  have h := (((hasDerivAt_id z).pow 3).inv (pow_ne_zero 3 hz)).const_mul c
  convert! h using 1
  norm_num only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one]
  field_simp

theorem hasFDerivAt_gradient_apply {x : Plane} (hx : x ≠ 0) (b : Plane) :
    HasFDerivAt (fun z => gradient z b)
      (antiLinear (2 * Complex.I * star b / (star x) ^ 3)) x := by
  have h := hasFDerivAt_conj_comp
    (hasDerivAt_const_div_sq (-Complex.I * star b) (star_ne_zero.mpr hx))
  convert! h using 1
  · funext z
    simp only [gradient, antiLinear_apply]
    ring
  · congr 1
    ring

/-- The first two directional derivatives of the actual K, in this order. -/
def secondKernel (x a b : Plane) : Plane :=
  fderiv ℝ (fun z : Plane => fderiv ℝ kernel z b) x a

theorem hasFDerivAt_kernel_derivative_apply {x : Plane} (hx : x ≠ 0) (b : Plane) :
    HasFDerivAt (fun z : Plane => fderiv ℝ kernel z b)
      (antiLinear (2 * Complex.I * star b / (star x) ^ 3)) x := by
  apply (hasFDerivAt_gradient_apply hx b).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with z hz
  rw [fderiv_kernel hz]

theorem secondKernel_eq {x : Plane} (hx : x ≠ 0) (a b : Plane) :
    secondKernel x a b = 2 * Complex.I * star a * star b / (star x) ^ 3 := by
  rw [secondKernel, (hasFDerivAt_kernel_derivative_apply hx b).fderiv, antiLinear_apply]
  ring

/-- A derivative of the true second derivative, rather than a postulated tensor. -/
theorem hasFDerivAt_secondKernel {x : Plane} (hx : x ≠ 0) (b c : Plane) :
    HasFDerivAt (fun z => secondKernel z b c)
      (antiLinear (-6 * Complex.I * star b * star c / (star x) ^ 4)) x := by
  have h := hasFDerivAt_conj_comp
    (hasDerivAt_const_div_cube (2 * Complex.I * star b * star c) (star_ne_zero.mpr hx))
  have h' : HasFDerivAt (fun z : Plane =>
      2 * Complex.I * star b * star c / (star z) ^ 3)
      (antiLinear (-6 * Complex.I * star b * star c / (star x) ^ 4)) x := by
    convert! h using 1
    congr 1
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with z hz
  exact secondKernel_eq hz b c

theorem fderiv_secondKernel {x : Plane} (hx : x ≠ 0) (b c : Plane) :
    fderiv ℝ (fun z => secondKernel z b c) x =
      antiLinear (-6 * Complex.I * star b * star c / (star x) ^ 4) :=
  (hasFDerivAt_secondKernel hx b c).fderiv

end EulerLean.KernelGradient
