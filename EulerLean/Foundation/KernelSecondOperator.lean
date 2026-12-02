import EulerLean.Foundation.KernelThirdDerivative
import EulerLean.Euler.KernelGradientCancellation

/-!
# The actual full real derivative of the physical kernel gradient

A genuine real continuous linear map sends a complex coefficient to its
anti-linear plane operator. Its norm is at most1. Composition with the
already proved reciprocal-square derivative gives the actual Frechet
derivative of KernelGradient.gradient away from the origin, as a FULL
operator-valued derivative, rather than assigned directional jets.

The explicit second operator has norm at most2/|x|^3 and is measurable,
including its totalized origin value. Its application to v,w is exactly
2*I*conj(v)*conj(w)/conj(x)^3, and at a NONZERO point it equals the already
proved actual iterated kernel derivative secondKernel. The coefficient
and full-operator estimates are kernel checked using primary CLM calculus.

This leaf prepares genuine dominated second differentiation of off-source
integrals. It does not claim a derivative formula at the kernel pole,
global PV representation, convolution derivative, Lp bound or omission of
the origin Dirac term. Those statements cannot be inferred from the
measurable totalized proxy alone.
-/

noncomputable section
namespace EulerLean.KernelSecondOperator
open KernelGradient

def antiLinearMap : Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  ((ContinuousLinearMap.compL ℝ Plane Plane Plane).flip Complex.conjCLE.toContinuousLinearMap).comp
    (ContinuousLinearMap.lsmul ℝ ℂ)

@[simp] theorem antiLinearMap_apply (c : Plane) : antiLinearMap c=antiLinear c := rfl

theorem norm_antiLinearMap_le_one : ‖antiLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro c
  rw [antiLinearMap_apply,norm_antiLinear,one_mul]

def secondOperator (x : Plane) : Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  antiLinearMap.comp (antiLinear (2*Complex.I/(star x)^3))

theorem measurable_secondOperator : Measurable secondOperator :=
  ((ContinuousLinearMap.compL ℝ Plane Plane (Plane →L[ℝ] Plane)) antiLinearMap).continuous.measurable.comp
    (KernelGradientCancellation.continuous_antiLinear.measurable.comp
      (measurable_const.div (Complex.continuous_conj.measurable.pow_const 3)))

theorem hasFDerivAt_gradient {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt gradient (secondOperator x) x := by
  have hc : HasFDerivAt (fun z : Plane => -Complex.I/(star z)^2)
      (antiLinear (2*Complex.I/(star x)^3)) x := by
    have h := hasFDerivAt_conj_comp (hasDerivAt_const_div_sq (-Complex.I) (star_ne_zero.mpr hx))
    convert! h using 1
    congr 1
    ring
  have hh := antiLinearMap.hasFDerivAt.comp x hc
  convert! hh using 1

theorem norm_secondOperator_le (x : Plane) : ‖secondOperator x‖ ≤ 2/‖x‖^3 := by
  calc
    _ ≤ ‖antiLinearMap‖*‖antiLinear (2*Complex.I/(star x)^3)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*‖antiLinear (2*Complex.I/(star x)^3)‖ :=
      mul_le_mul_of_nonneg_right norm_antiLinearMap_le_one (norm_nonneg _)
    _ = _ := by norm_num [norm_antiLinear,norm_div,norm_mul,norm_pow,norm_star]

theorem secondOperator_apply (x v w : Plane) :
    secondOperator x v w=2*Complex.I*star v*star w/(star x)^3 := by
  simp only [secondOperator,ContinuousLinearMap.comp_apply,antiLinearMap_apply,antiLinear_apply]
  ring

theorem secondOperator_apply_eq_secondKernel {x : Plane} (hx : x ≠ 0) (v w : Plane) :
    secondOperator x v w=secondKernel x v w := by
  rw [secondOperator_apply,secondKernel_eq hx]

end EulerLean.KernelSecondOperator
