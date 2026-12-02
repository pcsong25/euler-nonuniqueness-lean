import EulerLean.Foundation.Plane
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The true planar Jacobian determinant of a variational flow

This is a measure-preservation prerequisite for smooth divergence-free flow
approximations in Section 6.1. The determinant and trace are the actual real
linear-algebra operations. No flow or volume-preservation statement is assumed.
-/

noncomputable section

namespace EulerLean.Euler.JacobianArea

open ContinuousLinearMap

theorem det_coordinates (T : Plane →L[ℝ] Plane) :
    LinearMap.det T.toLinearMap = (T 1).re * (T Complex.I).im - (T Complex.I).re * (T 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

theorem trace_coordinates (T : Plane →L[ℝ] Plane) :
    LinearMap.trace ℝ Plane T.toLinearMap = (T 1).re + (T Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Fin.sum_univ_succ]

theorem apply_real_basis (T : Plane →L[ℝ] Plane) (z : Plane) :
    T z = z.re • T 1 + z.im • T Complex.I := by
  have hz : z = z.re • (1 : Plane) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  calc
    _ = T (z.re • (1 : Plane) + z.im • Complex.I) := congrArg T hz
    _ = _ := by rw [map_add, map_smul, map_smul]

/-- The two-dimensional Liouville identity for an actual variational equation.
No inverse of J, nor a pre-assumed Jacobian identity, is needed. -/
theorem hasDerivAt_det_of_variational {J : ℝ → Plane →L[ℝ] Plane}
    {A : Plane →L[ℝ] Plane} {t : ℝ}
    (hJ : HasDerivAt J (A.comp (J t)) t) :
    HasDerivAt (fun s => LinearMap.det (J s).toLinearMap)
      (LinearMap.trace ℝ Plane A.toLinearMap * LinearMap.det (J t).toLinearMap) t := by
  have h₁ := hJ.clm_apply (hasDerivAt_const t (1 : Plane))
  have hᵢ := hJ.clm_apply (hasDerivAt_const t Complex.I)
  have h11 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₁
  have h21 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h₁
  have h12 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hᵢ
  have h22 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hᵢ
  simp_rw [det_coordinates]
  apply ((h11.mul h22).sub (h12.mul h21)).congr_deriv
  simp only [comp_apply, map_zero, add_zero,
    trace_coordinates, Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [apply_real_basis A (J t 1), apply_real_basis A (J t Complex.I)]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Trace zero preserves the actual determinant along the variational
equation on a closed interval, including both endpoints. -/
theorem det_eq_initial_of_trace_zero {J : ℝ → Plane →L[ℝ] Plane}
    {A : ℝ → Plane →L[ℝ] Plane} {a b : ℝ} (hab : a ≤ b)
    (hJ : ∀ t ∈ Set.Icc a b, HasDerivAt J ((A t).comp (J t)) t)
    (htrace : ∀ t ∈ Set.Icc a b, LinearMap.trace ℝ Plane (A t).toLinearMap = 0) :
    LinearMap.det (J b).toLinearMap = LinearMap.det (J a).toLinearMap := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s => LinearMap.det (J s).toLinearMap) 0 t := by
    simpa only [htrace t ht, zero_mul] using hasDerivAt_det_of_variational (hJ t ht)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume a b)
  simpa only [intervalIntegral.integral_zero, sub_eq_zero] using hFTC.symm

/-- A true variational flow initialized by the identity has unit real
Jacobian determinant whenever its genuine velocity derivative has trace zero. -/
theorem det_eq_one_of_variational {J : ℝ → Plane →L[ℝ] Plane}
    {A : ℝ → Plane →L[ℝ] Plane} {a b : ℝ} (hab : a ≤ b)
    (hJ : ∀ t ∈ Set.Icc a b, HasDerivAt J ((A t).comp (J t)) t)
    (htrace : ∀ t ∈ Set.Icc a b, LinearMap.trace ℝ Plane (A t).toLinearMap = 0)
    (hinit : J a = ContinuousLinearMap.id ℝ Plane) :
    LinearMap.det (J b).toLinearMap = 1 := by
  rw [det_eq_initial_of_trace_zero hab hJ htrace, hinit]
  simp

end EulerLean.Euler.JacobianArea
