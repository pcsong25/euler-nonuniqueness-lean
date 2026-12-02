import EulerLean.Euler.CompactConvolutionLp

/-!
# Actual weighted time/convolution Fubini

Conjugate spatial Hölder and an actual integrable time weight prove
absolute product integrability before exchanging either integral. The
spatial fields need only be jointly a.e. strongly measurable, with genuine
uniform Lp sections. The vector-integral target is complete. No commutation of selected
Lp representatives or time/spatial integral is an input.
-/

noncomputable section

namespace EulerLean.Euler.TimeConvolutionFubini

open Set Filter MeasureTheory ContinuousLinearMap CompactConvolutionLp
open scoped ENNReal Convolution

variable {T E : Type*} [MeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure T} [SFinite μ]

omit [CompleteSpace E] in
theorem integral_norm_smul_le {p r : ℝ≥0∞} [ENNReal.HolderTriple r p 1]
    {f : Plane → E} (hf : MemLp f p volume) {k : Plane → ℝ} (hk : MemLp k r volume) :
    Integrable (fun y => k y • f y) volume ∧
      (∫ y, ‖k y • f y‖) ≤ (eLpNorm k r volume).toReal * (eLpNorm f p volume).toReal := by
  have hi : MemLp (fun y => k y • f y) 1 volume := hf.smul hk
  refine ⟨memLp_one_iff_integrable.mp hi, ?_⟩
  have hb : eLpNorm (fun y => k y • f y) 1 volume ≤ eLpNorm k r volume * eLpNorm f p volume := by
    simpa only [Pi.smul_def'] using
      (eLpNorm_smul_le_mul_eLpNorm (p := r) (q := p) (r := 1)
        hf.aestronglyMeasurable hk.aestronglyMeasurable)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hf.eLpNorm_ne_top) hb
  rw [ENNReal.toReal_mul] at h
  rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  simpa only [eLpNorm_one_eq_lintegral_enorm] using h

omit [SFinite μ] [CompleteSpace E] in
theorem integrable_weighted_product {p r : ℝ≥0∞} [ENNReal.HolderTriple r p 1]
    {F : T → Plane → E} (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume))
    {h : T → ℝ} (hh : Integrable h μ) {k : Plane → ℝ} (hk : MemLp k r volume)
    {M : ℝ} (_hM : 0 ≤ M)
    (hsections : ∀ᵐ t ∂μ, MemLp (F t) p volume ∧ (eLpNorm (F t) p volume).toReal ≤ M) :
    Integrable (fun z : T × Plane => h z.1 • (k z.2 • F z.1 z.2)) (μ.prod volume) := by
  have hj : AEStronglyMeasurable (fun z : T × Plane => h z.1 • (k z.2 • F z.1 z.2))
      (μ.prod volume) := hh.aestronglyMeasurable.comp_fst.smul (hk.aestronglyMeasurable.comp_snd.smul hF)
  apply (integrable_prod_iff hj).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [hsections] with t ht
    exact (integral_norm_smul_le ht.1 hk).1.smul (h t)
  · apply (hh.norm.mul_const ((eLpNorm k r volume).toReal * M)).mono'
      hj.norm.integral_prod_right'
    filter_upwards [hsections] with t ht
    have hb := (integral_norm_smul_le ht.1 hk).2
    rw [show (fun y => ‖h t • (k y • F t y)‖) =
      fun y => ‖h t‖ * ‖k y • F t y‖ by funext y; exact norm_smul _ _,
      integral_const_mul, Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (integral_nonneg fun y => norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left ht.2 ENNReal.toReal_nonneg)) (norm_nonneg _)

/-- Actual reflected translation puts the compact kernel on the tested
spatial variable; absolute integrability has already justified Fubini. -/
theorem convolve_time_average {p r : ℝ≥0∞} [ENNReal.HolderTriple r p 1]
    {F : T → Plane → E} (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume))
    {h : T → ℝ} (hh : Integrable h μ) {ρ : Plane → ℝ} (hρ : MemLp ρ r volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hsections : ∀ᵐ t ∂μ, MemLp (F t) p volume ∧ (eLpNorm (F t) p volume).toReal ≤ M)
    (x : Plane) :
    Integrable (fun z : T × Plane => h z.1 • (ρ (x - z.2) • F z.1 z.2)) (μ.prod volume) ∧
      convolve ρ (fun y => ∫ t, h t • F t y ∂μ) x =
        ∫ t, h t • convolve ρ (F t) x ∂μ := by
  have hk : MemLp (fun y => ρ (x - y)) r volume :=
    hρ.comp_measurePreserving ((volume : Measure Plane).measurePreserving_sub_left x)
  have hi := integrable_weighted_product hF hh hk hM hsections
  refine ⟨hi, ?_⟩
  simp only [convolve, convolution_eq_swap]
  change (∫ y : Plane, ρ (x - y) • ∫ t, h t • F t y ∂μ) =
    ∫ t, h t • (∫ y : Plane, ρ (x - y) • F t y ∂volume) ∂μ
  simp_rw [← integral_smul]
  have heq : (fun y : Plane => ∫ t, ρ (x - y) • (h t • F t y) ∂μ) =
      fun y => ∫ t, h t • (ρ (x - y) • F t y) ∂μ := by
    funext y
    exact integral_congr_ae (Eventually.of_forall fun t => smul_comm _ _ _)
  rw [heq]
  exact (integral_integral_swap hi).symm

end EulerLean.Euler.TimeConvolutionFubini
