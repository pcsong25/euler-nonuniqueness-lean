import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Actual backward-time prefix cost transfer

Source PDF p.66 uses elapsed backward time for EACH chosen terminal time.
The actual reflection s -> tau-s preserves Lebesgue measure restricted to
[0,tau], and acts on time only in a genuine product measure. A true whole-slab
L1 cost restricts to every prefix and pulls back through this map. Genuine
integrability precedes both Fubini exchanges and integral monotonicity.

For nonnegative costs the SAME original whole-slab integral bounds every
reflected prefix. No factor of the terminal time, global spatial error L1,
time-continuity hypothesis or intersection of exceptional sets over terminal
times is introduced. These are cost-transfer lemmas; flow existence, actual
backward ODEs and identification of inverse endpoints remain separate.
-/

noncomputable section
namespace EulerLean.TimeReflectionCosts
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology

/-- Elapsed backward time preserves the ACTUAL prefix time measure. -/
theorem measurePreserving_time (τ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ τ-s)
      ((volume : Measure ℝ).restrict (Icc 0 τ))
      ((volume : Measure ℝ).restrict (Icc 0 τ)) := by
  have heq : (fun s : ℝ ↦ τ-s) ⁻¹' Icc 0 τ = Icc 0 τ := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  simpa only [heq] using
    ((volume : Measure ℝ).measurePreserving_sub_left τ).restrict_preimage
      (s := Icc (0 : ℝ) τ) measurableSet_Icc

/-- The reflection acts on time only and preserves the actual spacetime prefix. -/
theorem measurePreserving_spacetime {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] (τ : ℝ) :
    MeasurePreserving (fun p : ℝ × E ↦ (τ-p.1,p.2))
      (((volume : Measure ℝ).restrict (Icc 0 τ)).prod ν)
      (((volume : Measure ℝ).restrict (Icc 0 τ)).prod ν) :=
  (measurePreserving_time τ).prod (MeasurePreserving.id ν)

/-- A genuine whole-interval scalar L1 cost pulls back to every prefix.
Nonnegativity gives a bound by the SAME original whole-interval integral. -/
theorem integrable_prefix_and_bound {T τ : ℝ} (hτ : τ ≤ T) {f : ℝ → ℝ}
    (hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hf0 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ f s) :
    Integrable (fun s ↦ f (τ-s)) ((volume : Measure ℝ).restrict (Icc 0 τ)) ∧
      (∫ s in Icc 0 τ, f (τ-s)) ≤ ∫ s in Icc 0 T, f s := by
  have hμ : (volume : Measure ℝ).restrict (Icc 0 τ) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hτ) le_rfl
  have hi := hf.mono_measure hμ
  refine ⟨(measurePreserving_time τ).integrable_comp_of_integrable hi, ?_⟩
  rw [(measurePreserving_time τ).integral_comp (Homeomorph.subLeft τ).measurableEmbedding]
  exact integral_mono_measure hμ hf0 hf

/-- A local spacetime L1 cost reflects on every actual prefix. Its genuine
Fubini integrals are bounded by the SAME fixed whole-time, fixed-space cost. -/
theorem integrable_spacetime_prefix_and_bound {T τ : ℝ} (hτ : τ ≤ T)
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {f : ℝ × E → ℝ}
    (hf : Integrable f (((volume : Measure ℝ).restrict (Icc 0 T)).prod ν))
    (hf0 : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod ν), 0 ≤ f p) :
    Integrable (fun p : ℝ × E ↦ f (τ-p.1,p.2))
        (((volume : Measure ℝ).restrict (Icc 0 τ)).prod ν) ∧
      (∫ s in Icc 0 τ, ∫ x, f (τ-s,x) ∂ν) ≤
        ∫ s in Icc 0 T, ∫ x, f (s,x) ∂ν := by
  have hμ : ((volume : Measure ℝ).restrict (Icc 0 τ)).prod ν ≤
      ((volume : Measure ℝ).restrict (Icc 0 T)).prod ν := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc le_rfl hτ) (le_refl (volume : Measure ℝ)))
    (le_refl ν)
  have hi := hf.mono_measure hμ
  have hr : Integrable (fun p : ℝ × E ↦ f (τ-p.1,p.2))
      (((volume : Measure ℝ).restrict (Icc 0 τ)).prod ν) :=
    (measurePreserving_spacetime ν τ).integrable_comp_of_integrable hi
  refine ⟨hr, ?_⟩
  have heq : (∫ p : ℝ × E, f (τ-p.1,p.2)
        ∂(((volume : Measure ℝ).restrict (Icc 0 τ)).prod ν)) =
      ∫ p : ℝ × E, f p ∂(((volume : Measure ℝ).restrict (Icc 0 τ)).prod ν) := by
    exact (measurePreserving_spacetime ν τ).integral_comp
      ((Homeomorph.subLeft τ).measurableEmbedding.prodMap MeasurableEmbedding.id) f
  rw [← integral_prod _ hr, heq, ← integral_prod _ hf]
  exact integral_mono_measure hμ hf0 hf

end EulerLean.TimeReflectionCosts
