import EulerLean.Euler.CanonicalVelocity
import EulerLean.Euler.KernelDivergence
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spatial distributional incompressibility of the actual canonical velocity

Source: (1.1), Definition 1.1 and Theorem 1.2, p. 3; Lemma 6.2, p. 64,
arXiv:2610.40553v1. The kernel is exactly the manuscript's normalized kernel.

The joint kernel-test density is proved absolutely integrable using a near/far
split and the measure-preserving shear `(x,y) ↦ (x-y,y)`. Fubini is then justified.
The translated-test identity invokes the whole-plane kernel divergence theorem,
including its singular origin. No Fubini or divergence assertion is assumed.

These are spatial statements at a fixed time. The spacetime weak-divergence
interface and its local velocity-integrability condition are separate.
-/

namespace EulerLean.Euler

open MeasureTheory Set

/-- The actual two-variable density used to test the canonical velocity. -/
noncomputable def canonicalTestDensity (ω : Plane → ℝ) (ψ : Plane → ℝ)
    (p : Plane × Plane) : ℝ :=
  fderiv ℝ ψ p.1 (ω p.2 • kernel (p.1 - p.2))

/-- Absolute product integrability follows from actual `L¹` vorticity and a
compact smooth test. The singular near kernel is proved integrable, not assumed. -/
theorem canonicalTestDensity_integrable {ω : Plane → ℝ} (hω : Integrable ω volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (canonicalTestDensity ω ψ)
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
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    hω.aestronglyMeasurable.comp_snd
  have hkprod : AEStronglyMeasurable (fun p : Plane × Plane ↦ kernel (p.1 - p.2))
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    (measurable_kernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (canonicalTestDensity ω ψ)
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    (hψ.continuous_fderiv_apply (by simp)).comp_aestronglyMeasurable
      (measurable_fst.aestronglyMeasurable.prodMk (hωprod.smul hkprod))
  apply (hnear_prod.add hfar_prod).mono' hmeas
  exact Filter.Eventually.of_forall fun p ↦ by
    have hbase : ‖canonicalTestDensity ω ψ p‖ ≤
        ‖fderiv ℝ ψ p.1‖ * (‖ω p.2‖ * ‖kernel (p.1 - p.2)‖) := by
      simpa only [canonicalTestDensity, norm_smul] using
        (fderiv ℝ ψ p.1).le_opNorm (ω p.2 • kernel (p.1 - p.2))
    by_cases hp : p.1 - p.2 ∈ Metric.ball (0 : Plane) 1
    · have hnear_value : nearKernel (p.1 - p.2) = kernel (p.1 - p.2) :=
        indicator_of_mem hp kernel
      calc
        ‖canonicalTestDensity ω ψ p‖ ≤ C * (‖ω p.2‖ * ‖kernel (p.1 - p.2)‖) :=
          hbase.trans (mul_le_mul_of_nonneg_right (hC p.1) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = C * (‖nearKernel (p.1 - p.2)‖ * ‖ω p.2‖) := by rw [hnear_value]; ring
        _ ≤ C * (‖nearKernel (p.1 - p.2)‖ * ‖ω p.2‖) + ‖fderiv ℝ ψ p.1‖ * ‖ω p.2‖ :=
          le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hnear_value : nearKernel (p.1 - p.2) = 0 := indicator_of_notMem hp kernel
      have hk : ‖kernel (p.1 - p.2)‖ ≤ 1 :=
        norm_kernel_le_one_of_one_le (le_of_not_gt (fun h ↦ hp (by
          simpa only [Metric.mem_ball, dist_zero_right] using h)))
      calc
        ‖canonicalTestDensity ω ψ p‖ ≤ ‖fderiv ℝ ψ p.1‖ * (‖ω p.2‖ * 1) :=
          hbase.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hk (norm_nonneg _)) (norm_nonneg _))
        _ = C * (‖nearKernel (p.1 - p.2)‖ * ‖ω p.2‖) + ‖fderiv ℝ ψ p.1‖ * ‖ω p.2‖ := by
          rw [hnear_value, norm_zero, zero_mul, mul_zero, zero_add, mul_one]

/-- Translating a compact smooth test gives the full kernel identity at every
translated singularity, with actual integrability. -/
theorem translated_kernel_distributionally_divergenceFree {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (y : Plane) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (kernel (x - y))) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (kernel (x - y))) = 0 := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Plane ↦ ψ (z + y)) :=
    hψ.comp (contDiff_id.add contDiff_const)
  have hcompact : HasCompactSupport (fun z : Plane ↦ ψ (z + y)) :=
    hc.comp_homeomorph (Homeomorph.addRight y)
  have hshift := kernel_distributionally_divergenceFree hsmooth hcompact
  have hint : Integrable (fun z : Plane ↦ fderiv ℝ ψ (z + y) (kernel z)) volume := by
    simpa only [fderiv_comp_add_right] using hshift.1
  refine ⟨?_, ?_⟩
  · simpa only [sub_add_cancel] using hint.comp_sub_right y
  · calc
      (∫ x : Plane, fderiv ℝ ψ x (kernel (x - y))) =
          ∫ z : Plane, fderiv ℝ ψ (z + y) (kernel z) := by
        simpa only [add_sub_cancel_right] using
          (integral_add_right_eq_self (fun x : Plane ↦ fderiv ℝ ψ x (kernel (x - y))) y).symm
      _ = 0 := by simpa only [fderiv_comp_add_right] using hshift.2

/-- The canonical velocity is spatially divergence free under the minimal `L¹`
vorticity and genuine a.e. convolution conditions. No `L³` hypothesis is needed. -/
theorem canonical_spatial_distributionally_divergenceFree {ω : Plane → ℝ} {u : Plane → Plane}
    (hω : MemLp ω 1 volume)
    (hcanonical : ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y : Plane ↦ ω y • kernel (x - y)) volume ∧
        u x = ∫ y : Plane, ω y • kernel (x - y))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (u x)) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (u x)) = 0 := by
  have hproduct := canonicalTestDensity_integrable (memLp_one_iff_integrable.mp hω) hψ hc
  have heq : (fun x : Plane ↦ fderiv ℝ ψ x (u x)) =ᵐ[volume]
      (fun x : Plane ↦ ∫ y : Plane, canonicalTestDensity ω ψ (x, y)) := by
    filter_upwards [hcanonical] with x hx
    rw [hx.2]
    exact ((fderiv ℝ ψ x).integral_comp_comm hx.1).symm
  refine ⟨hproduct.integral_prod_left.congr heq.symm, ?_⟩
  calc
    (∫ x : Plane, fderiv ℝ ψ x (u x)) =
        ∫ x : Plane, ∫ y : Plane, canonicalTestDensity ω ψ (x, y) := integral_congr_ae heq
    _ = ∫ y : Plane, ∫ x : Plane, canonicalTestDensity ω ψ (x, y) :=
      integral_integral_swap hproduct
    _ = 0 := by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun y ↦ by
        change (∫ x : Plane, canonicalTestDensity ω ψ (x, y)) = 0
        simp only [canonicalTestDensity, map_smul, smul_eq_mul]
        rw [integral_const_mul, (translated_kernel_distributionally_divergenceFree hψ hc y).2,
          mul_zero]

/-- At every physical time, the existing canonical-velocity interface implies
the genuine spatial weak-divergence identity from its actual `L¹` slice. -/
theorem IsCanonicalVelocity.spatial_distributionally_divergenceFree
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} (hcanonical : IsCanonicalVelocity ω u)
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane ↦ fderiv ℝ ψ x (u t x)) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (u t x)) = 0 :=
  canonical_spatial_distributionally_divergenceFree (hω t ht) (hcanonical t ht) hψ hc

end EulerLean.Euler
