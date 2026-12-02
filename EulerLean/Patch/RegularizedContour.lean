import EulerLean.Patch.RadialDomain
import EulerLean.Patch.LogPotentialGradient

/-!
# Genuine fixed-regularization contour identity

Source: the smooth-log regularization of (7.11), PDF p.82. This module
reuses the actual existing regularizedLog and regularizedKernel, rather
than assuming a stream/kernel or contour formula. The true real derivative
of the reflected scalar proves J grad_y Greg_epsilon(x-y)=-K_epsilon(x-y).

The actual radial-domain Green theorem gives the exact negative boundary
integral for every observation point, including boundary points. Both
surface and line integrabilities are proved BEFORE interpreting the
integrals. The final corollary uses the literal constant patch density
sigma/pi on the actual domain and the existing regularized velocity.
Here epsilon>0 is the smoothing parameter and sigma is the signed source
strength. No singular epsilon->0 passage, area constraint, contour PDE or
full Lemma3.4 conclusion is asserted by this component.
-/

noncomputable section
namespace EulerLean.Patch.RegularizedContour
open Set MeasureTheory Metric LogPotentialGradient Euler
open scoped Interval

theorem gradient_reflected_regularizedLog {ε : ℝ} (hε : 0 < ε) (x y : Plane) :
    gradient (fun y => regularizedLog ε (x - y)) y =
      -((‖x - y‖ ^ 2 + ε ^ 2)⁻¹ • (x - y)) := by
  have hd := (hasFDerivAt_regularizedLog hε (x - y)).comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  simp only [Function.comp_def] at hd
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, hd.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, zero_sub, _root_.neg_apply,
    ContinuousLinearMap.id_apply, regularizedDifferential, _root_.smul_apply,
    innerSL_apply_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_neg_left, inner_neg_right, real_inner_smul_left, mul_neg]

theorem perp_gradient_reflected_regularizedLog {ε : ℝ} (hε : 0 < ε) (x y : Plane) :
    perp (gradient (fun y => regularizedLog ε (x - y)) y) =
      -LogKernelRegularization.regularizedKernel ε (x - y) := by
  rw [gradient_reflected_regularizedLog hε, perp_neg, perp_real_smul]
  rfl

theorem integral_kernel_eq_boundary {ε : ℝ} (hε : 0 < ε) {R : ℝ → ℝ}
    (hR : ContDiff ℝ 1 R) (hpos : ∀ θ, 0 < R θ) (hclose : R Real.pi = R (-Real.pi))
    (x : Plane) :
    IntegrableOn (fun y => LogKernelRegularization.regularizedKernel ε (x - y))
      (RadialDomain.domain R) volume ∧
    IntervalIntegrable (fun θ => regularizedLog ε (x - RadialDomain.contour R θ) •
      deriv (RadialDomain.contour R) θ) volume (-Real.pi) Real.pi ∧
    (∫ y in RadialDomain.domain R, LogKernelRegularization.regularizedKernel ε (x - y)) =
      -(∫ θ in -Real.pi..Real.pi, regularizedLog ε (x - RadialDomain.contour R θ) •
        deriv (RadialDomain.contour R) θ) := by
  let F : Plane → ℝ := fun y => regularizedLog ε (x - y)
  have hF : ContDiff ℝ 1 F := ((contDiff_regularizedLog hε).of_le (by simp)).comp
    (contDiff_const.sub contDiff_id)
  have hcZ := RadialDomain.contDiff_contour hR
  have hKc : Continuous (fun y => LogKernelRegularization.regularizedKernel ε (x - y)) :=
    (LogKernelRegularization.continuous_regularizedKernel hε).comp (continuous_const.sub continuous_id)
  refine ⟨RadialDomain.integrableOn_domain hR.continuous hKc,
    ((hF.continuous.comp hcZ.continuous).smul hcZ.continuous_deriv_one).intervalIntegrable _ _, ?_⟩
  have hg := (RadialDomain.integral_perp_gradient hF hR hpos hclose).2
  change (∫ y in RadialDomain.domain R,
    perp (gradient (fun y => regularizedLog ε (x - y)) y)) = _ at hg
  simp_rw [perp_gradient_reflected_regularizedLog hε] at hg
  rw [integral_neg] at hg
  exact neg_eq_iff_eq_neg.mp hg

theorem velocity_patch_eq_boundary (σ : ℝ) {ε : ℝ} (hε : 0 < ε) {R : ℝ → ℝ}
    (hR : ContDiff ℝ 1 R) (hpos : ∀ θ, 0 < R θ) (hclose : R Real.pi = R (-Real.pi))
    (x : Plane) :
    Integrable (fun y => (RadialDomain.domain R).indicator (fun _ => σ / Real.pi) y •
      LogKernelRegularization.regularizedKernel ε (x - y)) volume ∧
    LogKernelRegularization.velocity ε ((RadialDomain.domain R).indicator (fun _ => σ / Real.pi)) x =
      -(σ / Real.pi) • (∫ θ in -Real.pi..Real.pi,
        regularizedLog ε (x - RadialDomain.contour R θ) • deriv (RadialDomain.contour R) θ) := by
  have hk := integral_kernel_eq_boundary hε hR hpos hclose x
  have hm := RadialDomain.measurableSet_domain hR.continuous
  have heq : (fun y => (RadialDomain.domain R).indicator (fun _ => σ / Real.pi) y •
      LogKernelRegularization.regularizedKernel ε (x - y)) =
      (RadialDomain.domain R).indicator
        (fun y => (σ / Real.pi) • LogKernelRegularization.regularizedKernel ε (x - y)) := by
    funext y
    by_cases hy : y ∈ RadialDomain.domain R <;>
      simp only [indicator, hy, ↓reduceIte, zero_smul]
  have hi : IntegrableOn (fun y => (σ / Real.pi) •
      LogKernelRegularization.regularizedKernel ε (x - y)) (RadialDomain.domain R) volume := by
    change Integrable ((σ / Real.pi) • (fun y : Plane =>
      LogKernelRegularization.regularizedKernel ε (x - y)))
      ((volume : Measure Plane).restrict (RadialDomain.domain R))
    exact Integrable.smul _ hk.1
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hi.integrable_indicator hm
  · change (∫ y, (RadialDomain.domain R).indicator (fun _ => σ / Real.pi) y •
      LogKernelRegularization.regularizedKernel ε (x - y)) = _
    rw [heq, integral_indicator hm, integral_smul, hk.2.2, smul_neg, neg_smul]

end EulerLean.Patch.RegularizedContour
