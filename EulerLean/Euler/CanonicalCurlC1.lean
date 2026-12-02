import EulerLean.Euler.CanonicalCurl
import EulerLean.Euler.KernelRadialBounds
import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Genuine origin-including canonical curl against every compact C1 test

The existing actual kernel proof uses only a continuous compact first
Fréchet derivative and the genuine C1 radial FTC. This module makes that
regularity explicit without changing frozen source files. Absolute kernel
and product integrability precede polar integration, CLM commutation, and
Fubini. The final actual-canonical wrapper derives its integrability from
L1/L-infinity data. No approximation or curl identity is assumed.
-/

namespace EulerLean.Euler.CanonicalCurlC1

open MeasureTheory Set
open scoped ENNReal Interval

/-- The actual whole-plane curl pairing is absolutely integrable. -/
theorem kernel_curl_test_integrable {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z : Plane ↦ fderiv ℝ ψ z (perp (kernel z))) volume := by
  have hk := locallyIntegrable_kernel.integrableOn_isCompact hc
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by norm_num))
  have hmeas : AEStronglyMeasurable (fun z : Plane ↦ fderiv ℝ ψ z (perp (kernel z)))
      ((volume : Measure Plane).restrict (tsupport ψ)) :=
    (hψ.continuous_fderiv_apply (by norm_num)).comp_aestronglyMeasurable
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

/-- The generic absolute polar change of variables applies to the actual
C1 tested density before radial FTC or Fubini. -/
theorem polar_kernel_curl_test_integrable {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 *
      fderiv ℝ ψ (kernelCircle p.1 p.2) (perp (kernel (kernelCircle p.1 p.2))))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  apply polar_integrable_of_measurable_integrable
    ((hψ.continuous_fderiv_apply (by norm_num)).measurable.comp
      (measurable_id.prodMk (measurable_const.mul measurable_kernel)))
  exact kernel_curl_test_integrable hψ hc

/-- Radial FTC gives the actual origin contribution on each ray. Compact
support and the isometric radial embedding justify the endpoint at infinity. -/
theorem integral_radial_kernel_curl_test {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (θ : ℝ) :
    (∫ r in Ioi (0 : ℝ), r *
      fderiv ℝ ψ (kernelCircle r θ) (perp (kernel (kernelCircle r θ)))) = ψ 0 := by
  let g : ℝ → ℝ := fun r ↦ ψ (kernelCircle r θ)
  have hradius : ContDiff ℝ 1 (fun r : ℝ ↦ kernelCircle r θ) := by
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  have hg : ContDiff ℝ 1 g := hψ.comp hradius
  have hgc : HasCompactSupport g :=
    hc.comp_isClosedEmbedding (isometry_kernelCircle_radius θ).isClosedEmbedding
  have hd (r : ℝ) : deriv g r = fderiv ℝ ψ (kernelCircle r θ) (kernelCircle 1 θ) :=
    (((hψ.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r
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
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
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
/-- Genuine absolute product integrability uses local `L¹` of the singular
kernel and its bounded far field, together with the actual `L¹` vorticity. -/
theorem canonicalCurlTestDensity_integrable {ω : Plane → ℝ} (hω : Integrable ω volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (canonicalCurlTestDensity ω ψ)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
  let nearKernel : Plane → Plane := (Metric.ball (0 : Plane) 1).indicator kernel
  have hnear : Integrable nearKernel volume :=
    (integrableOn_kernel_ball 1).integrable_indicator Metric.isOpen_ball.measurableSet
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by norm_num))
  have hD : Integrable (fderiv ℝ ψ) volume :=
    (hψ.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have hnear_prod : Integrable
      (fun p : Plane × Plane ↦ C * (‖nearKernel (p.1 - p.2)‖ * ‖ω p.2‖))
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    ((measurePreserving_sub_prod (volume : Measure Plane) (volume : Measure Plane)).integrable_comp_of_integrable
      (hnear.norm.mul_prod hω.norm)).const_mul C
  have hfar_prod : Integrable (fun p : Plane × Plane ↦ ‖fderiv ℝ ψ p.1‖ * ‖ω p.2‖)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := hD.norm.mul_prod hω.norm
  have hωprod : AEStronglyMeasurable (fun p : Plane × Plane ↦ ω p.2)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := hω.aestronglyMeasurable.comp_snd
  have hkprod : AEStronglyMeasurable (fun p : Plane × Plane ↦ kernel (p.1 - p.2))
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    (measurable_kernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (canonicalCurlTestDensity ω ψ)
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    (hψ.continuous_fderiv_apply (by norm_num)).comp_aestronglyMeasurable
      (measurable_fst.aestronglyMeasurable.prodMk ((hωprod.smul hkprod).const_mul Complex.I))
  apply (hnear_prod.add hfar_prod).mono' hmeas
  exact Filter.Eventually.of_forall fun p ↦ by
    have hbase : ‖canonicalCurlTestDensity ω ψ p‖ ≤
        ‖fderiv ℝ ψ p.1‖ * (‖ω p.2‖ * ‖kernel (p.1 - p.2)‖) := by
      simpa only [canonicalCurlTestDensity, norm_perp, norm_smul] using
        (fderiv ℝ ψ p.1).le_opNorm (perp (ω p.2 • kernel (p.1 - p.2)))
    by_cases hp : p.1 - p.2 ∈ Metric.ball (0 : Plane) 1
    · have hnear_value : nearKernel (p.1 - p.2) = kernel (p.1 - p.2) := indicator_of_mem hp kernel
      calc
        _ ≤ C * (‖ω p.2‖ * ‖kernel (p.1 - p.2)‖) :=
          hbase.trans (mul_le_mul_of_nonneg_right (hC p.1) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = C * (‖nearKernel (p.1 - p.2)‖ * ‖ω p.2‖) := by rw [hnear_value]; ring
        _ ≤ C * (‖nearKernel (p.1 - p.2)‖ * ‖ω p.2‖) + ‖fderiv ℝ ψ p.1‖ * ‖ω p.2‖ :=
          le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hnear_value : nearKernel (p.1 - p.2) = 0 := indicator_of_notMem hp kernel
      have hk : ‖kernel (p.1 - p.2)‖ ≤ 1 :=
        norm_kernel_le_one_of_one_le (le_of_not_gt (fun h ↦ hp (by
          simpa only [Metric.mem_ball, dist_zero_right] using h)))
      calc
        _ ≤ ‖fderiv ℝ ψ p.1‖ * (‖ω p.2‖ * 1) :=
          hbase.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hk (norm_nonneg _)) (norm_nonneg _))
        _ = C * (‖nearKernel (p.1 - p.2)‖ * ‖ω p.2‖) + ‖fderiv ℝ ψ p.1‖ * ‖ω p.2‖ := by
          rw [hnear_value, norm_zero, zero_mul, mul_zero, zero_add, mul_one]

/-- The full physical kernel curl identity translated to any pole. -/
theorem translated_kernel_distributional_curl {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (y : Plane) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (perp (kernel (x - y)))) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (perp (kernel (x - y)))) = 2 * Real.pi * ψ y := by
  have hsmooth : ContDiff ℝ 1 (fun z : Plane ↦ ψ (z + y)) :=
    hψ.comp (contDiff_id.add contDiff_const)
  have hcompact : HasCompactSupport (fun z : Plane ↦ ψ (z + y)) :=
    hc.comp_homeomorph (Homeomorph.addRight y)
  have hshift := kernel_distributional_curl hsmooth hcompact
  have hint : Integrable (fun z : Plane ↦ fderiv ℝ ψ (z + y) (perp (kernel z))) volume := by
    simpa only [fderiv_comp_add_right] using hshift.1
  refine ⟨?_, ?_⟩
  · simpa only [sub_add_cancel] using hint.comp_sub_right y
  · calc
      _ = ∫ z : Plane, fderiv ℝ ψ (z + y) (perp (kernel z)) := by
        simpa only [add_sub_cancel_right] using
          (integral_add_right_eq_self
            (fun x : Plane ↦ fderiv ℝ ψ x (perp (kernel (x - y)))) y).symm
      _ = _ := by simpa only [fderiv_comp_add_right, zero_add] using hshift.2

/-- Minimal `L¹` vorticity and the actual canonical integral imply physical
distributional curl `2π ω`. Both the tested curl and the right-hand pairing
are proved absolutely integrable. -/
theorem canonical_spatial_distributional_curl {ω : Plane → ℝ} {u : Plane → Plane}
    (hω : MemLp ω 1 volume)
    (hcanonical : ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y : Plane ↦ ω y • kernel (x - y)) volume ∧
        u x = ∫ y : Plane, ω y • kernel (x - y))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (perp (u x))) volume ∧
      Integrable (fun x : Plane ↦ ω x * ψ x) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (perp (u x))) = 2 * Real.pi * ∫ x : Plane, ω x * ψ x := by
  have hproduct := canonicalCurlTestDensity_integrable (memLp_one_iff_integrable.mp hω) hψ hc
  have heq : (fun x : Plane ↦ fderiv ℝ ψ x (perp (u x))) =ᵐ[volume]
      (fun x : Plane ↦ ∫ y : Plane, canonicalCurlTestDensity ω ψ (x, y)) := by
    filter_upwards [hcanonical] with x hx
    rw [hx.2]
    exact (((fderiv ℝ ψ x).comp ((ContinuousLinearMap.mul ℝ Plane) Complex.I)).integral_comp_comm hx.1).symm
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hright : Integrable (fun x : Plane ↦ ω x * ψ x) volume :=
    (memLp_one_iff_integrable.mp hω).smul_bdd C hψ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  refine ⟨hproduct.integral_prod_left.congr heq.symm, hright, ?_⟩
  calc
    _ = ∫ x : Plane, ∫ y : Plane, canonicalCurlTestDensity ω ψ (x, y) := integral_congr_ae heq
    _ = ∫ y : Plane, ∫ x : Plane, canonicalCurlTestDensity ω ψ (x, y) := integral_integral_swap hproduct
    _ = ∫ y : Plane, ω y * (2 * Real.pi * ψ y) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y ↦ by
        simp only [canonicalCurlTestDensity, perp_real_smul, map_smul, smul_eq_mul]
        rw [integral_const_mul, (translated_kernel_distributional_curl hψ hc y).2]
    _ = ∫ y : Plane, (2 * Real.pi) * (ω y * ψ y) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ ↦ by ring
    _ = _ := integral_const_mul _ _


/-- The actual pointwise canonical field discharges the convolution
predicate from genuine L1/L-infinity membership at every spatial point. -/
theorem canonical_curl {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane => fderiv ℝ ψ x (perp (canonicalVelocity ω x))) volume ∧
      Integrable (fun x : Plane => ω x * ψ x) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (perp (canonicalVelocity ω x))) =
        2 * Real.pi * ∫ x : Plane, ω x * ψ x := by
  apply canonical_spatial_distributional_curl h1 _ hψ hc
  exact Filter.Eventually.of_forall fun x =>
    ⟨integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x, rfl⟩

/-- The two physical orientations differ by the actual minus sign. -/
theorem inner_perp_gradient_eq (ψ : Plane → ℝ) (x u : Plane) :
    inner ℝ u (perp (gradient ψ x)) = -(fderiv ℝ ψ x (perp u)) := by
  have hD : fderiv ℝ ψ x (perp u) = inner ℝ (gradient ψ x) (perp u) := by
    rw [← toDual_gradient]
    rfl
  rw [hD]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, perp_re, perp_im]
  ring

/-- The literal compact C1 stream-test identity, with both genuine
tested integrabilities and the physical factor minus 2π. -/
theorem canonical_inner_perp_gradient {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane => inner ℝ (canonicalVelocity ω x) (perp (gradient ψ x))) volume ∧
      Integrable (fun x : Plane => ω x * ψ x) volume ∧
      (∫ x : Plane, inner ℝ (canonicalVelocity ω x) (perp (gradient ψ x))) =
        -(2 * Real.pi) * ∫ x : Plane, ω x * ψ x := by
  have ht := canonical_curl h1 hTop hψ hc
  have heq : (fun x : Plane => inner ℝ (canonicalVelocity ω x) (perp (gradient ψ x))) =
      fun x : Plane => -(fderiv ℝ ψ x (perp (canonicalVelocity ω x))) :=
    funext fun x => inner_perp_gradient_eq ψ x _
  rw [heq]
  exact ⟨ht.1.neg, ht.2.1, by rw [integral_neg, ht.2.2, neg_mul]⟩

end EulerLean.Euler.CanonicalCurlC1
