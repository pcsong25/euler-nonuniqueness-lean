import EulerLean.Euler.KernelDivergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The physical curl normalization of the actual Biot–Savart kernel

Source: equation (1.1), PDF p. 3, and the normalization paragraph of Lemma 6.2,
PDF p. 64, arXiv:2610.40553v1. The kernel is `x^⊥ / |x|²`, without `1/(2π)`.
For a real test, its curl pairing is `Dψ (perp K) = K₁ ψ_y - K₂ ψ_x`.
-/

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal Interval

theorem norm_perp (z : Plane) : ‖perp z‖ = ‖z‖ := by simp [perp]

theorem perp_real_smul (a : ℝ) (z : Plane) : perp (a • z) = a • perp z := by
  simp only [perp, Complex.real_smul]
  ring

/-- The radius along the actual real polar parametrization is its Euclidean norm. -/
theorem norm_kernelCircle_eq_abs (r θ : ℝ) : ‖kernelCircle r θ‖ = |r| := by
  have hs : ‖kernelCircle r θ‖ ^ 2 = r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_kernelCircle]
  nlinarith [norm_nonneg (kernelCircle r θ), abs_nonneg r, sq_abs r]

/-- At fixed angle the full radial line is an actual isometric embedding. -/
theorem isometry_kernelCircle_radius (θ : ℝ) : Isometry (fun r : ℝ ↦ kernelCircle r θ) := by
  apply isometry_iff_dist_eq.mpr
  intro a b
  have hsub : kernelCircle a θ - kernelCircle b θ = kernelCircle (a - b) θ := by
    simp only [kernelCircle, Complex.ofReal_sub]
    ring
  rw [dist_eq_norm, hsub, norm_kernelCircle_eq_abs, Real.dist_eq]

theorem hasDerivAt_kernelCircle_radius (r θ : ℝ) :
    HasDerivAt (fun a : ℝ ↦ kernelCircle a θ) (kernelCircle 1 θ) r := by
  have h := ((hasDerivAt_id r).ofReal_comp).mul_const
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)
  simpa only [kernelCircle, id_eq, Complex.ofReal_one, one_mul] using h

/-- The actual positive-radius curl density is minus the radial test derivative.
The sign includes the second counterclockwise perpendicular rotation. -/
theorem polar_kernel_curl_density {ψ : Plane → ℝ} {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r * fderiv ℝ ψ (kernelCircle r θ) (perp (kernel (kernelCircle r θ))) =
      -(fderiv ℝ ψ (kernelCircle r θ) (kernelCircle 1 θ)) := by
  have hcircle : kernelCircle r θ = r • kernelCircle 1 θ := by
    simp only [kernelCircle, Complex.real_smul, Complex.ofReal_one, one_mul]
  have hcoef : r * (r ^ 2)⁻¹ * r = 1 := by
    field_simp
  have hvec : r • perp (kernel (kernelCircle r θ)) = -kernelCircle 1 θ := by
    rw [kernel, perp_real_smul, perp_perp, normSq_kernelCircle, hcircle]
    simp only [smul_neg, smul_smul]
    rw [← mul_assoc, hcoef, one_smul]
  calc
    _ = fderiv ℝ ψ (kernelCircle r θ) (r • perp (kernel (kernelCircle r θ))) := by
      rw [map_smul, smul_eq_mul]
    _ = _ := by rw [hvec, map_neg]

/-- The actual whole-plane curl pairing is absolutely integrable. -/
theorem kernel_curl_test_integrable {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z : Plane ↦ fderiv ℝ ψ z (perp (kernel z))) volume := by
  have hk := locallyIntegrable_kernel.integrableOn_isCompact hc
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by simp))
  have hmeas : AEStronglyMeasurable (fun z : Plane ↦ fderiv ℝ ψ z (perp (kernel z)))
      ((volume : Measure Plane).restrict (tsupport ψ)) :=
    (hψ.continuous_fderiv_apply (by simp)).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk
        (measurable_const.mul measurable_kernel).aestronglyMeasurable.restrict)
  have hK : IntegrableOn (fun z : Plane ↦ fderiv ℝ ψ z (perp (kernel z))) (tsupport ψ) volume := by
    apply (hk.norm.const_mul C).mono hmeas
    exact Filter.Eventually.of_forall fun z ↦ by
      calc
        _ ≤ ‖fderiv ℝ ψ z‖ * ‖perp (kernel z)‖ := (fderiv ℝ ψ z).le_opNorm _
        _ = ‖fderiv ℝ ψ z‖ * ‖kernel z‖ := by rw [norm_perp]
        _ ≤ C * ‖kernel z‖ := mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
        _ ≤ ‖C * ‖kernel z‖‖ := le_abs_self _
  apply hK.integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [fderiv_of_notMem_tsupport ℝ hz]
  rfl

/-- The concrete test pairing has the standard physical curl sign. -/
theorem curl_test_pairing_eq_coordinates (ψ : Plane → ℝ) (z v : Plane) :
    fderiv ℝ ψ z (perp v) =
      v.re * fderiv ℝ ψ z Complex.I - v.im * fderiv ℝ ψ z 1 := by
  have hv : perp v = (-v.im) • (1 : Plane) + v.re • Complex.I := by
    apply Complex.ext <;> simp [perp, Complex.real_smul]
  rw [hv, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Nonnegative polar change of variables transfers the actual absolute
integrability before any radial FTC or product-integral interchange. -/
theorem polar_kernel_curl_test_integrable {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 *
      fderiv ℝ ψ (kernelCircle p.1 p.2) (perp (kernel (kernelCircle p.1 p.2))))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  let F : Plane → ℝ := fun z ↦ fderiv ℝ ψ z (perp (kernel z))
  have hFmeas : Measurable F :=
    (hψ.continuous_fderiv_apply (by simp)).measurable.comp
      (measurable_id.prodMk (measurable_const.mul measurable_kernel))
  have hFint : Integrable F volume := kernel_curl_test_integrable hψ hc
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

/-- Radial FTC gives the actual origin contribution on each ray. Compact
support and the isometric radial embedding justify the endpoint at infinity. -/
theorem integral_radial_kernel_curl_test {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (θ : ℝ) :
    (∫ r in Ioi (0 : ℝ), r *
      fderiv ℝ ψ (kernelCircle r θ) (perp (kernel (kernelCircle r θ)))) = ψ 0 := by
  let g : ℝ → ℝ := fun r ↦ ψ (kernelCircle r θ)
  have hradius : ContDiff ℝ 1 (fun r : ℝ ↦ kernelCircle r θ) := by
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  have hg : ContDiff ℝ 1 g := (hψ.of_le (by simp)).comp hradius
  have hgc : HasCompactSupport g :=
    hc.comp_isClosedEmbedding (isometry_kernelCircle_radius θ).isClosedEmbedding
  have hd (r : ℝ) : deriv g r = fderiv ℝ ψ (kernelCircle r θ) (kernelCircle 1 θ) :=
    (((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_kernelCircle_radius r θ)).deriv
  have hFTC := HasCompactSupport.integral_Ioi_deriv_eq hg hgc 0
  calc
    _ = ∫ r in Ioi (0 : ℝ), -(deriv g r) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [polar_kernel_curl_density hr θ, hd]
    _ = -(∫ r in Ioi (0 : ℝ), deriv g r) := integral_neg _
    _ = ψ 0 := by rw [hFTC]; simp [g, kernelCircle]

/-- The physical distributional curl of the manuscript's actual kernel is
`2π δ₀`. This tested identity includes the origin and has genuine integrability. -/
theorem kernel_distributional_curl {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z : Plane ↦ fderiv ℝ ψ z (perp (kernel z))) volume ∧
      (∫ z : Plane, fderiv ℝ ψ z (perp (kernel z))) = 2 * Real.pi * ψ 0 := by
  refine ⟨kernel_curl_test_integrable hψ hc, ?_⟩
  rw [← Complex.integral_comp_polarCoord_symm
    (fun z : Plane ↦ fderiv ℝ ψ z (perp (kernel z)))]
  simp only [polarCoord_target, polarCoord_symm_eq_kernelCircle, smul_eq_mul]
  have hpolar := polar_kernel_curl_test_integrable hψ hc
  rw [Measure.volume_eq_prod] at hpolar ⊢
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 *
      fderiv ℝ ψ (kernelCircle p.1 p.2) (perp (kernel (kernelCircle p.1 p.2))))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
        ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))) := by
    simpa only [Measure.prod_restrict, IntegrableOn] using hpolar
  rw [← Measure.prod_restrict, integral_prod_symm _ hprod]
  simp only [integral_radial_kernel_curl_test hψ hc]
  rw [setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
  ring

end EulerLean.Euler
