import EulerLean.Euler.SmoothCanonicalRieszL2
import EulerLean.Foundation.KernelHormander
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# A genuine smooth physical L2 kernel certificate

For an actual real smooth compact source rho, the full real operator-valued
Frechet derivative of K*rho belongs to L2 and has norm at most
8*pi*||rho||_2. The physical scalar row bounds come from the identified
actual Riesz operator. Two genuine finite-L2 norm triangles, together with
the real basis 1,i and the Euclidean complex norm, give the full operator
norm estimate. No global L2 velocity is assumed.

Outside the ACTUAL closed support, an open ball supplies positive separation
from every nonzero source label. On a smaller observation ball the actual
operator derivative integrand is bounded by ||rho(y)||*(gap/2)^(-2), which
is integrable from the genuine compact source. The primary dominated
parameter-integral theorem therefore differentiates the ORIGINAL canonical
integral locally. Zero-density labels are handled as constant zero functions
before any singular-kernel derivative is used. The genuine operator integral
is proved integrable before taking its value.

At the final off-support point this gives the exact representation by
rho(y) times fderiv K(x-y). No differentiation at the singular origin is
claimed or required, and this off-source representation does not discard
the origin term in the full distributional gradient. There is no principal
value, general-q bound, weak-type estimate or pressure conclusion here.
-/

noncomputable section
namespace EulerLean.Euler.SmoothCanonicalL2Kernel
open Set Filter MeasureTheory KernelGradient
open scoped ENNReal Topology

theorem norm_two_le_of_pointwise {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : Plane → E} {g : Plane → F} {h : Plane → G}
    (_hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hpoint : ∀ x : Plane, ‖f x‖ ≤ ‖g x‖ + ‖h x‖) :
    (eLpNorm f 2 volume).toReal ≤ (eLpNorm g 2 volume).toReal + (eLpNorm h 2 volume).toReal := by
  have he : eLpNorm f 2 volume ≤ eLpNorm (fun x => ‖g x‖ + ‖h x‖) 2 volume :=
    eLpNorm_mono fun x => by simpa only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hpoint x
  have ht := eLpNorm_add_le hg.norm.aestronglyMeasurable hh.norm.aestronglyMeasurable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have ht' : eLpNorm (fun x => ‖g x‖ + ‖h x‖) 2 volume ≤ eLpNorm g 2 volume + eLpNorm h 2 volume := by
    convert! ht using 1; simp only [eLpNorm_norm]
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_ne_top, hh.eLpNorm_ne_top⟩) (he.trans ht')
  simpa only [ENNReal.toReal_add hg.eLpNorm_ne_top hh.eLpNorm_ne_top] using hr

theorem norm_operator_le_columns (T : Plane →L[ℝ] Plane) : ‖T‖ ≤ ‖T 1‖ + ‖T Complex.I‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [JacobianArea.apply_real_basis]
  calc
    _ ≤ ‖v.re • T 1‖ + ‖v.im • T Complex.I‖ := norm_add_le _ _
    _ = |v.re| * ‖T 1‖ + |v.im| * ‖T Complex.I‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖T 1‖ + ‖v‖ * ‖T Complex.I‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm v) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (norm_nonneg _))
    _ = _ := by ring

theorem memLp_and_norm_fderiv_le {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (fderiv ℝ (canonicalVelocity ρ)) 2 volume ∧
      (eLpNorm (fderiv ℝ (canonicalVelocity ρ)) 2 volume).toReal ≤
        (8 * Real.pi) * (eLpNorm ρ 2 volume).toReal := by
  have hD := SmoothCanonicalGradientLp.memLp_two_fderiv_canonicalVelocity hρ hc
  have hcol (e : Plane) : MemLp (fun x : Plane => fderiv ℝ (canonicalVelocity ρ) x e) 2 volume :=
    (ContinuousLinearMap.apply ℝ Plane e).comp_memLp' hD
  have hreal (e : Plane) := norm_two_le_of_pointwise (hcol e)
    (Complex.reCLM.comp_memLp' (hcol e)) (Complex.imCLM.comp_memLp' (hcol e))
    (fun x => by simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs]
      using Complex.norm_le_abs_re_add_abs_im _)
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hreal
  have hop := norm_two_le_of_pointwise hD (hcol 1) (hcol Complex.I)
    (fun x => norm_operator_le_columns _)
  have hr0 := SmoothCanonicalRieszL2.norm_re_gradient_le hρ hc 0
  have hr1 := SmoothCanonicalRieszL2.norm_re_gradient_le hρ hc 1
  have hi0 := SmoothCanonicalRieszL2.norm_im_gradient_le hρ hc 0
  have hi1 := SmoothCanonicalRieszL2.norm_im_gradient_le hρ hc 1
  simp only [SmoothCanonicalRieszL2.basis_zero, SmoothCanonicalRieszL2.basis_one] at hr0 hr1 hi0 hi1
  exact ⟨hD, by linarith [hreal 1, hreal Complex.I]⟩

theorem exists_positive_separation {ρ : Plane → ℝ} {x : Plane} (hx : x ∉ tsupport ρ) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ tsupport ρ, d ≤ ‖x - y‖ := by
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hx)
  refine ⟨d, hd, ?_⟩
  intro y hy
  by_contra h
  have hmem : y ∈ Metric.ball x d := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using lt_of_not_ge h
  exact hball hmem hy

theorem hasFDerivAt_of_separation {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {x : Plane} {d : ℝ} (hd : 0 < d) (hsep : ∀ y ∈ tsupport ρ, d ≤ ‖x - y‖) :
    Integrable (fun y : Plane => ρ y • KernelGradient.gradient (x - y)) volume ∧
      HasFDerivAt (canonicalVelocity ρ) (∫ y : Plane, ρ y • KernelGradient.gradient (x - y)) x := by
  have hhalf : 0 < d / 2 := by positivity
  have hlow {y z : Plane} (hy : y ∈ tsupport ρ) (hz : z ∈ Metric.ball x (d / 2)) :
      d / 2 ≤ ‖z - y‖ := by
    have hz' : ‖x - z‖ < d / 2 := by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz
    have ht : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x z y
    linarith [hsep y hy]
  have hbound : ∀ y : Plane, ∀ z ∈ Metric.ball x (d / 2),
      ‖ρ y • KernelGradient.gradient (z - y)‖ ≤ ‖ρ y‖ * (d / 2)⁻¹ ^ 2 := by
    intro y z hz
    rw [norm_smul, KernelGradient.norm_gradient]
    by_cases hy : ρ y = 0
    · simp [hy]
    ·
      have hyS : y ∈ tsupport ρ := subset_tsupport ρ (by exact hy)
      have hn := hlow hyS hz
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (lt_of_lt_of_le hhalf hn) hhalf).mpr hn) 2) (norm_nonneg _)
  have hmeas (z : Plane) : AEStronglyMeasurable
      (fun y : Plane => ρ y • KernelGradient.gradient (z - y)) volume :=
    hρ.continuous.aestronglyMeasurable.smul
      ((KernelGradientCancellation.measurable_gradient.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have hmajor : Integrable (fun y : Plane => ‖ρ y‖ * (d / 2)⁻¹ ^ 2) volume :=
    (hρ.continuous.integrable_of_hasCompactSupport hc).norm.mul_const _
  have hi : Integrable (fun y : Plane => ρ y • KernelGradient.gradient (x - y)) volume :=
    hmajor.mono' (hmeas x) (Eventually.of_forall fun y => hbound y x (Metric.mem_ball_self hhalf))
  refine ⟨hi, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y : Plane => ρ y • kernel (z - y))
    (F' := fun z y : Plane => ρ y • KernelGradient.gradient (z - y))
    (bound := fun y => ‖ρ y‖ * (d / 2)⁻¹ ^ 2) (Metric.ball_mem_nhds x hhalf)
  · exact Eventually.of_forall fun z => hρ.continuous.aestronglyMeasurable.smul
      ((measurable_kernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  · exact RegularizedKernel.integrable_integrand hρ hc x
  · exact hmeas x
  · exact Eventually.of_forall hbound
  · exact hmajor
  · exact Eventually.of_forall fun y z hz => by
      by_cases hy : ρ y = 0
      · have he₀ : (fun z : Plane => ρ y • kernel (z - y)) = fun _ => (0 : Plane) := by
          funext z
          rw [hy]
          exact zero_smul ℝ _
        have he₁ : ρ y • KernelGradient.gradient (z - y) = 0 := by
          rw [hy]
          exact zero_smul ℝ (KernelGradient.gradient (z - y))
        rw [he₀, he₁]
        exact hasFDerivAt_const (𝕜 := ℝ) (0 : Plane) z
      · have hyS : y ∈ tsupport ρ := subset_tsupport ρ hy
        have hn : z - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hhalf (hlow hyS hz))
        convert! ((KernelGradient.hasFDerivAt_kernel hn).comp z
          ((hasFDerivAt_id z).sub_const y)).const_smul (ρ y) using 1

theorem fderiv_eq_integral_off_support {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {x : Plane} (hx : x ∉ tsupport ρ) :
    Integrable (fun y : Plane => ρ y • fderiv ℝ kernel (x - y)) volume ∧
      fderiv ℝ (canonicalVelocity ρ) x = ∫ y : Plane, ρ y • fderiv ℝ kernel (x - y) := by
  obtain ⟨d, hd, hs⟩ := exists_positive_separation hx
  have h := hasFDerivAt_of_separation hρ hc hd hs
  have he : (fun y : Plane => ρ y • KernelGradient.gradient (x - y)) =
      fun y => ρ y • fderiv ℝ kernel (x - y) := by
    funext y
    by_cases hy : ρ y = 0
    · rw [hy]
      exact (zero_smul ℝ (KernelGradient.gradient (x - y))).trans
        (zero_smul ℝ (fderiv ℝ kernel (x - y))).symm
    · have hn : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hd (hs y (subset_tsupport ρ hy)))
      rw [KernelGradient.fderiv_kernel hn]
  rw [he] at h
  exact ⟨h.1, h.2.fderiv⟩

end EulerLean.Euler.SmoothCanonicalL2Kernel
