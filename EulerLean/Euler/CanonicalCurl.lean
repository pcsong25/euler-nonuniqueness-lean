import EulerLean.Euler.CanonicalDivergence
import EulerLean.Euler.KernelCurl

/-!
# Physical curl of the actual canonical convolution

Source: equation (1.1), Definition 1.1, PDF p. 3, and Lemma 6.2's normalization
paragraph, PDF p. 64, arXiv:2610.40553v1. For the actual kernel without `1/(2π)`,
the canonical velocity has physical distributional curl `2π ω`.

The full origin-including kernel identity is translated to each singular point.
A near/far split proves absolute joint integrability before Fubini and the
continuous-linear-map change of order with the actual canonical integral.
Only actual `L¹` vorticity is needed; no `L³`, curl, or Fubini oracle is assumed.
-/

namespace EulerLean.Euler

open MeasureTheory Set

/-- The actual joint scalar density testing physical curl. -/
noncomputable def canonicalCurlTestDensity (ω : Plane → ℝ) (ψ : Plane → ℝ)
    (p : Plane × Plane) : ℝ :=
  fderiv ℝ ψ p.1 (perp (ω p.2 • kernel (p.1 - p.2)))

/-- Genuine absolute product integrability uses local `L¹` of the singular
kernel and its bounded far field, together with the actual `L¹` vorticity. -/
theorem canonicalCurlTestDensity_integrable {ω : Plane → ℝ} (hω : Integrable ω volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (canonicalCurlTestDensity ω ψ)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
  let nearKernel : Plane → Plane := (Metric.ball (0 : Plane) 1).indicator kernel
  have hnear : Integrable nearKernel volume :=
    (integrableOn_kernel_ball 1).integrable_indicator Metric.isOpen_ball.measurableSet
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by simp))
  have hD : Integrable (fderiv ℝ ψ) volume :=
    (hψ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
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
    (hψ.continuous_fderiv_apply (by simp)).comp_aestronglyMeasurable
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
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (y : Plane) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (perp (kernel (x - y)))) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (perp (kernel (x - y)))) = 2 * Real.pi * ψ y := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Plane ↦ ψ (z + y)) :=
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
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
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

/-- The exact normalization holds at every physical time for the same actual
representatives in the canonical-velocity interface. -/
theorem IsCanonicalVelocity.spatial_distributional_curl
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} (hcanonical : IsCanonicalVelocity ω u)
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (perp (u t x))) volume ∧
      Integrable (fun x : Plane ↦ ω t x * ψ x) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (perp (u t x))) = 2 * Real.pi * ∫ x : Plane, ω t x * ψ x :=
  canonical_spatial_distributional_curl (hω t ht) (hcanonical t ht) hψ hc

/-- Every actual Definition 1.1 evolution has physical curl `2π ω` at every
time. Its given exponent stays arbitrary `p > 1`; no construction exponent is needed. -/
theorem LagrangianEulerEvolution.spatial_distributional_curl
    {p : ℝ} {hp : 1 < p} {ω₀ : Plane → ℝ} (e : LagrangianEulerEvolution p hp ω₀)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (perp (e.velocity t x))) volume ∧
      Integrable (fun x : Plane ↦ e.vorticity t x * ψ x) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (perp (e.velocity t x))) =
        2 * Real.pi * ∫ x : Plane, e.vorticity t x * ψ x :=
  e.canonical.spatial_distributional_curl e.vorticity_l1.memLp t ht hψ hc

end EulerLean.Euler
