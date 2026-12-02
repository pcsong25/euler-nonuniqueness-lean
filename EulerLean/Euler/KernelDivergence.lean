import EulerLean.Foundation.KernelIntegrability
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Distributional incompressibility of the normalized planar kernel

Source: (1.1), p. 3, and Lemma 6.2, p. 64, arXiv:2610.40553v1.
The kernel is the actual `x^⊥/|x|²`, extended by zero at the origin.
All tests and derivatives are real, and smoothness is explicitly `C∞`.

The whole-plane tested identity includes the singular origin. Polar absolute
integrability is established using the nonnegative change-of-variables theorem
before Fubini. Applying this identity to a vorticity convolution still requires
a separate translated-test and absolute-integrability argument.
-/

noncomputable section

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal Interval

/-- Every compact smooth scalar test yields an actually integrable kernel pairing. -/
theorem kernel_test_integrable {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z : Plane ↦ fderiv ℝ ψ z (kernel z)) volume := by
  have hk := locallyIntegrable_kernel.integrableOn_isCompact hc
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by simp))
  have hmeas : AEStronglyMeasurable (fun z : Plane ↦ fderiv ℝ ψ z (kernel z))
      ((volume : Measure Plane).restrict (tsupport ψ)) :=
    (hψ.continuous_fderiv_apply (by simp)).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk measurable_kernel.aestronglyMeasurable.restrict)
  have hK : IntegrableOn (fun z : Plane ↦ fderiv ℝ ψ z (kernel z)) (tsupport ψ) volume := by
    apply (hk.norm.const_mul C).mono hmeas
    exact Filter.Eventually.of_forall fun z ↦ by
      calc
        ‖fderiv ℝ ψ z (kernel z)‖ ≤ ‖fderiv ℝ ψ z‖ * ‖kernel z‖ :=
          (fderiv ℝ ψ z).le_opNorm _
        _ ≤ C * ‖kernel z‖ := mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
        _ ≤ ‖C * ‖kernel z‖‖ := le_abs_self _
  apply hK.integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [fderiv_of_notMem_tsupport ℝ hz]
  rfl

/-- The actual real angular parametrization of a circle. -/
def kernelCircle (r θ : ℝ) : Plane :=
  (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)

theorem continuous_kernelCircle (r : ℝ) : Continuous (kernelCircle r) := by
  exact ((Complex.continuous_ofReal.comp Real.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul_const Complex.I)).const_mul r

theorem hasDerivAt_kernelCircle (r θ : ℝ) :
    HasDerivAt (kernelCircle r) (perp (kernelCircle r θ)) θ := by
  have h := (((Real.hasDerivAt_cos θ).ofReal_comp).add
    (((Real.hasDerivAt_sin θ).ofReal_comp).mul_const Complex.I)).const_mul (r : ℂ)
  apply h.congr_deriv
  apply Complex.ext <;> simp [kernelCircle, perp]

theorem normSq_kernelCircle (r θ : ℝ) : Complex.normSq (kernelCircle r θ) = r ^ 2 := by
  rw [EulerLean.normSq_eq_coordinates]
  simp only [kernelCircle, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  calc
    (r * (Real.cos θ + (Real.sin θ * 0 - 0 * 1)) - 0 *
      (0 + (Real.sin θ * 1 + 0 * 0))) ^ 2 +
        (r * (0 + (Real.sin θ * 1 + 0 * 0)) + 0 *
          (Real.cos θ + (Real.sin θ * 0 - 0 * 1))) ^ 2 =
        r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The integral of the real angular derivative is zero on each entire circle. -/
theorem integral_circle_test_derivative_eq_zero {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      fderiv ℝ ψ (kernelCircle r θ) (perp (kernelCircle r θ))) = 0 := by
  have hd (θ : ℝ) : HasDerivAt (fun θ ↦ ψ (kernelCircle r θ))
      (fderiv ℝ ψ (kernelCircle r θ) (perp (kernelCircle r θ))) θ :=
    ((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_kernelCircle r θ)
  have hcont : Continuous (fun θ ↦
      fderiv ℝ ψ (kernelCircle r θ) (perp (kernelCircle r θ))) :=
    (hψ.continuous_fderiv_apply (by simp)).comp
      ((continuous_kernelCircle r).prodMk (continuous_const.mul (continuous_kernelCircle r)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -Real.pi) (b := Real.pi) (fun θ _ ↦ hd θ) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at h
  simpa [kernelCircle] using h

/-- On every positive-radius circle, the angular integral of the actual polar
kernel-test density vanishes. -/
theorem integral_polar_kernel_test_eq_zero {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (r : ℝ) (hr : 0 < r) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      r * fderiv ℝ ψ (kernelCircle r θ) (kernel (kernelCircle r θ))) = 0 := by
  have hcoef : r * (r ^ 2)⁻¹ = r⁻¹ := by
    rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have heq (θ : ℝ) :
      r * fderiv ℝ ψ (kernelCircle r θ) (kernel (kernelCircle r θ)) =
        r⁻¹ * fderiv ℝ ψ (kernelCircle r θ) (perp (kernelCircle r θ)) := by
    simp only [kernel, normSq_kernelCircle, map_smul, smul_eq_mul]
    rw [← mul_assoc, hcoef]
  calc
    _ = ∫ θ in Ioo (-Real.pi) Real.pi,
        r⁻¹ * fderiv ℝ ψ (kernelCircle r θ) (perp (kernelCircle r θ)) :=
      integral_congr_ae (Filter.Eventually.of_forall heq)
    _ = r⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi,
        fderiv ℝ ψ (kernelCircle r θ) (perp (kernelCircle r θ)) := integral_const_mul _ _
    _ = 0 := by rw [integral_circle_test_derivative_eq_zero hψ r, mul_zero]

/-- The complex polar parametrization is exactly the chosen real circle parametrization. -/
theorem polarCoord_symm_eq_kernelCircle (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = kernelCircle p.1 p.2 := by
  simpa only [kernelCircle] using Complex.polarCoord_symm_apply p

theorem continuous_uncurry_kernelCircle :
    Continuous (fun p : ℝ × ℝ ↦ kernelCircle p.1 p.2) := by
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    (((Complex.continuous_ofReal.comp Real.continuous_cos).comp continuous_snd).add
      (((Complex.continuous_ofReal.comp Real.continuous_sin).comp continuous_snd).mul_const
        Complex.I))

/-- Absolute integrability survives the genuine polar change of variables.
The nonnegative change-of-variables theorem transfers finiteness, so no totalized
Bochner integral is used to infer integrability. -/
theorem polar_kernel_test_integrable {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 * fderiv ℝ ψ (kernelCircle p.1 p.2) (kernel (kernelCircle p.1 p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  let F : Plane → ℝ := fun z ↦ fderiv ℝ ψ z (kernel z)
  have hFmeas : Measurable F :=
    (hψ.continuous_fderiv_apply (by simp)).measurable.comp
      (measurable_id.prodMk measurable_kernel)
  have hFint : Integrable F volume := kernel_test_integrable hψ hc
  refine ⟨(measurable_fst.mul
    (hFmeas.comp continuous_uncurry_kernelCircle.measurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * ‖F (kernelCircle p.1 p.2)‖ₑ := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simp only [F, enorm_mul, Real.enorm_of_nonneg hp.1.le]
    _ = ∫⁻ z : Plane, ‖F z‖ₑ := by
      simpa only [polarCoord_target, polarCoord_symm_eq_kernelCircle, smul_eq_mul] using
        Complex.lintegral_comp_polarCoord_symm (fun z : Plane ↦ ‖F z‖ₑ)
    _ < ⊤ := hasFiniteIntegral_iff_enorm.mp hFint.hasFiniteIntegral

/-- The actual singular kernel is divergence free in distributions on the entire
plane, including the origin. The tested density is genuinely integrable. -/
theorem kernel_distributionally_divergenceFree {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z : Plane ↦ fderiv ℝ ψ z (kernel z)) volume ∧
      (∫ z : Plane, fderiv ℝ ψ z (kernel z)) = 0 := by
  refine ⟨kernel_test_integrable hψ hc, ?_⟩
  rw [← Complex.integral_comp_polarCoord_symm (fun z : Plane ↦ fderiv ℝ ψ z (kernel z))]
  simp only [polarCoord_target, polarCoord_symm_eq_kernelCircle, smul_eq_mul]
  have hpolar := polar_kernel_test_integrable hψ hc
  rw [Measure.volume_eq_prod] at hpolar ⊢
  rw [setIntegral_prod _ hpolar]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact integral_polar_kernel_test_eq_zero hψ r hr

end EulerLean.Euler
