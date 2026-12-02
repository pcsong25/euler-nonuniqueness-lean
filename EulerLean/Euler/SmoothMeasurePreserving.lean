import EulerLean.Euler.JacobianArea
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Genuine Jacobian change of variables for smooth planar maps

A bijective differentiable planar map with unit absolute real determinant
preserves actual Lebesgue measure. The variational corollary uses the true
trace-zero determinant theorem, without assuming measure preservation.
Constructing the smooth approximating flows remains a separate step.
-/

noncomputable section

namespace EulerLean.Euler.SmoothMeasurePreserving

open MeasureTheory Set

theorem measurePreserving_of_bijective_abs_det_one
    {f : Plane → Plane} {df : Plane → Plane →L[ℝ] Plane}
    (hf : ∀ x, HasFDerivAt f (df x) x) (hbij : Function.Bijective f)
    (hdet : ∀ x, |LinearMap.det (df x).toLinearMap| = 1) :
    MeasurePreserving f volume volume := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  refine ⟨hcont.measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Plane)
    (s := univ) (by simp : NullMeasurableSet (univ : Set Plane) (volume : Measure Plane))
    (fun x _ => (hf x).hasFDerivWithinAt) hbij.injective.injOn
  have himage : f '' univ = univ := by rw [image_univ, hbij.surjective.range_eq]
  simpa only [Measure.restrict_univ, himage, hdet, ENNReal.ofReal_one,
    withDensity_const, one_smul] using h

theorem measurePreserving_of_bijective_det_one
    {f : Plane → Plane} {df : Plane → Plane →L[ℝ] Plane}
    (hf : ∀ x, HasFDerivAt f (df x) x) (hbij : Function.Bijective f)
    (hdet : ∀ x, LinearMap.det (df x).toLinearMap = 1) :
    MeasurePreserving f volume volume := by
  apply measurePreserving_of_bijective_abs_det_one hf hbij
  intro x
  rw [hdet x, abs_one]

/-- The actual variational ODE, initial identity and trace zero give the
Jacobian certificate required by genuine change of variables. -/
theorem measurePreserving_of_variational
    {f : Plane → Plane} {J A : Plane → ℝ → Plane →L[ℝ] Plane} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x, HasFDerivAt f (J x b) x) (hbij : Function.Bijective f)
    (hJ : ∀ x, ∀ t ∈ Icc a b, HasDerivAt (J x) ((A x t).comp (J x t)) t)
    (htrace : ∀ x, ∀ t ∈ Icc a b, LinearMap.trace ℝ Plane (A x t).toLinearMap = 0)
    (hinit : ∀ x, J x a = ContinuousLinearMap.id ℝ Plane) :
    MeasurePreserving f volume volume := by
  apply measurePreserving_of_bijective_det_one hf hbij
  intro x
  exact JacobianArea.det_eq_one_of_variational hab (hJ x) (htrace x) (hinit x)

end EulerLean.Euler.SmoothMeasurePreserving
