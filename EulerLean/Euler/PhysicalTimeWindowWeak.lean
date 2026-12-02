import EulerLean.Euler.PositiveTimeDilationWeak

/-!
# The weak Euler equations in the original coordinates of a finite window

On each (0,T) × ℝ², the following lemmas transfer local integrability and
both distributional identities from the rescaled unit evolution. All tests
are in the original physical coordinates, and their integrals are genuine.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PhysicalTimeWindowWeak
open Set MeasureTheory WeakEquation PositiveTimeDilationTests PositiveTimeDilationMeasure

structure Test (T : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ × Plane → F) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compactSupport : HasCompactSupport φ
  supported : tsupport φ ⊆ slab T

theorem pull_test {T : ℝ} (hT : 0 < T) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × Plane → F} (h : Test T φ) : IsInteriorTest (φ ∘ timeMap T) := by
  refine ⟨h.smooth.comp (timeMap T).contDiff, h.compactSupport.comp_homeomorph (homeomorph hT), ?_⟩
  change tsupport (φ ∘ homeomorph hT) ⊆ spacetimeSlab
  rw [tsupport_comp_eq_preimage, ← preimage_slab hT]
  exact preimage_mono h.supported

theorem push_pull {T : ℝ} (hT : 0 < T) {F : Type*} (φ : ℝ × Plane → F) :
    pushTest T (φ ∘ timeMap T) = φ := by
  funext ⟨t,x⟩
  simp only [pushTest, Function.comp_apply, timeMap_apply, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

theorem local_of_pull {E : Type*} [NormedAddCommGroup E] {f : ℝ × Plane → E}
    {T : ℝ} (hT : 0 < T) (h : LocallyIntegrableOn (f ∘ timeMap T) spacetimeSlab) :
    LocallyIntegrableOn f (slab T) := by
  apply (locallyIntegrableOn_iff (isOpen_slab _).isLocallyClosed).mpr
  intro k hk hc
  have hpre : IsCompact (timeMap T ⁻¹' k) := (homeomorph hT).isCompact_preimage.mpr hc
  have hs : timeMap T ⁻¹' k ⊆ spacetimeSlab := by
    rw [← preimage_slab hT]
    exact preimage_mono hk
  have hi := h.integrableOn_compact_subset hs hpre
  have hmp := onSet hT hc.measurableSet
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hT)).ne'
    ENNReal.ofReal_ne_top).mp ((hmp.integrable_comp_emb (homeomorph hT).measurableEmbedding).mp hi)

private theorem tested {T c : ℝ} (hT : 0 < T) (hc : c ≠ 0) {f F : ℝ × Plane → ℝ}
    (h : ∀ z, F z = c * f (timeMap T z)) (hi : Integrable F spacetimeVolume)
    (hz : (∫ z, F z ∂spacetimeVolume) = 0) :
    IntegrableOn f (slab T) volume ∧ (∫ z in slab T, f z) = 0 := by
  have hp : Integrable (f ∘ timeMap T) spacetimeVolume := by
    have := hi.const_mul c⁻¹
    simpa only [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, Function.comp_def] using this
  have hm := (onSlab hT).integrable_comp_emb (g := f) (homeomorph hT).measurableEmbedding
  refine ⟨(integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hT)).ne'
    ENNReal.ofReal_ne_top).mp (hm.mp hp), ?_⟩
  simp_rw [h] at hz
  rw [integral_const_mul, integral_comp hT] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)).resolve_left (inv_ne_zero hT.ne')

theorem equations {T : ℝ} (hT : 0 < T) {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (h : IsWeakEuler (fun s x => T • u (T*s) x) (fun s x => T^2 * P (T*s) x)) :
    LocallyIntegrableOn (Function.uncurry u) (slab T) ∧
    LocallyIntegrableOn (fun z : ℝ × Plane => ‖u z.1 z.2‖^2) (slab T) ∧
    LocallyIntegrableOn (Function.uncurry P) (slab T) ∧
    (∀ φ : ℝ × Plane → Plane, Test T φ →
      IntegrableOn (momentumDensity u P φ) (slab T) volume ∧
        (∫ z in slab T, momentumDensity u P φ z) = 0) ∧
    (∀ ψ : ℝ × Plane → ℝ, Test T ψ →
      IntegrableOn (divergenceDensity u ψ) (slab T) volume ∧
        (∫ z in slab T, divergenceDensity u ψ z) = 0) := by
  have hl := h.1.locallyIntegrable
  refine ⟨local_of_pull hT ?_, local_of_pull hT ?_, local_of_pull hT ?_, ?_, ?_⟩
  · have hu := hl.velocity.smul T⁻¹
    change LocallyIntegrableOn (fun z : ℝ × Plane => T⁻¹ • T • u (T*z.1) z.2) spacetimeSlab at hu
    change LocallyIntegrableOn (fun z : ℝ × Plane => u (T*z.1) z.2) spacetimeSlab
    simpa only [smul_smul, inv_mul_cancel₀ hT.ne', one_smul] using hu
  · have hu := hl.velocity_sq.smul (T^2)⁻¹
    change LocallyIntegrableOn (fun z : ℝ × Plane => (T^2)⁻¹ * ‖T • u (T*z.1) z.2‖^2) spacetimeSlab at hu
    change LocallyIntegrableOn (fun z : ℝ × Plane => ‖u (T*z.1) z.2‖^2) spacetimeSlab
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hT, mul_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'), one_mul] using hu
  · have hP := hl.pressure.smul (T^2)⁻¹
    change LocallyIntegrableOn (fun z : ℝ × Plane => (T^2)⁻¹ * (T^2 * P (T*z.1) z.2)) spacetimeSlab at hP
    change LocallyIntegrableOn (fun z : ℝ × Plane => P (T*z.1) z.2) spacetimeSlab
    simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'), one_mul] using hP
  · intro φ hφ
    have ht := pull_test hT hφ
    apply tested hT (pow_ne_zero 2 hT.ne') _ (h.1.tested_integrable _ ht) (h.1.momentum_eq _ ht)
    intro z
    simpa only [push_pull hT] using momentum hT u P ht z
  · intro ψ hψ
    have ht := pull_test hT hψ
    apply tested hT hT.ne' _ (h.2.tested_integrable _ ht) (h.2.divergence_eq _ ht)
    intro z
    simpa only [push_pull hT] using divergence hT u ht z

end EulerLean.Euler.PhysicalTimeWindowWeak
