import EulerLean.Euler.PositiveTimeDilationTests
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Changes of variables on finite Euler time windows

Scaling the time coordinate by a positive number sends Lebesgue measure
to its reciprocal multiple. The image and Jacobian are retained for open
slabs and for arbitrary compact subsets used in local integrability.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PositiveTimeDilationMeasure
open Set MeasureTheory WeakEquation PositiveTimeDilationTests
open scoped ENNReal

def slab (b : ℝ) : Set (ℝ × Plane) := Ioo 0 b ×ˢ univ

theorem isOpen_slab (b : ℝ) : IsOpen (slab b) := isOpen_Ioo.prod isOpen_univ

theorem slab_subset {a b : ℝ} (h : a ≤ b) : slab a ⊆ slab b :=
  fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans_le h⟩, hz.2⟩

theorem preimage_slab {a : ℝ} (ha : 0 < a) : timeMap a ⁻¹' slab a = spacetimeSlab := by
  ext z
  change ((0 < a * z.1 ∧ a * z.1 < a) ∧ z.2 ∈ (univ : Set Plane)) ↔
    ((0 < z.1 ∧ z.1 < 1) ∧ z.2 ∈ (univ : Set Plane))
  rw [mul_pos_iff_of_pos_left ha, mul_lt_iff_lt_one_right ha]

theorem preserving {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (timeMap a) volume (ENNReal.ofReal a⁻¹ • volume) := by
  refine ⟨(timeMap a).continuous.measurable, ?_⟩
  change Measure.map (Prod.map (fun t : ℝ => a * t) (id : Plane → Plane))
      ((volume : Measure ℝ).prod volume) = _
  have mt : Measurable (fun t : ℝ => a * t) := measurable_const.mul measurable_id
  rw [← Measure.map_prod_map _ _ mt (measurable_id : Measurable (id : Plane → Plane)),
    Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.map_id,
    Measure.prod_smul_left]
  rfl

theorem onSet {a : ℝ} (ha : 0 < a) {s : Set (ℝ × Plane)} (hs : MeasurableSet s) :
    MeasurePreserving (timeMap a) (volume.restrict (timeMap a ⁻¹' s))
      (ENNReal.ofReal a⁻¹ • volume.restrict s) := by
  have h := preserving ha
  refine ⟨h.measurable, ?_⟩
  rw [← Measure.restrict_map h.measurable hs, h.map_eq, Measure.restrict_smul]

theorem onSlab {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (timeMap a) spacetimeVolume
      (ENNReal.ofReal a⁻¹ • volume.restrict (slab a)) := by
  simpa only [preimage_slab ha, spacetimeVolume] using (onSet ha (isOpen_slab a).measurableSet)

theorem locallyIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℝ × Plane → F}
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hf : LocallyIntegrableOn f spacetimeSlab) :
    LocallyIntegrableOn (f ∘ timeMap a) spacetimeSlab := by
  apply (locallyIntegrableOn_iff (isOpen_slab 1).isLocallyClosed).mpr
  intro k hk hkc
  have himg := hkc.image (timeMap a).continuous
  have hsub : timeMap a '' k ⊆ spacetimeSlab := by
    rintro _ ⟨z, hz, rfl⟩
    apply slab_subset ha₁
    exact (show z ∈ timeMap a ⁻¹' slab a from (preimage_slab ha).symm ▸ hk hz)
  have hi := hf.integrableOn_compact_subset hsub himg
  have hmp := onSet ha himg.measurableSet
  have he : Function.Injective (timeMap a) := (homeomorph ha).injective
  have hpre := Set.preimage_image_eq k he
  rw [hpre] at hmp
  exact hmp.integrable_comp_of_integrable (hi.smul_measure ENNReal.ofReal_ne_top)

theorem integral_comp {a : ℝ} (ha : 0 < a) (f : ℝ × Plane → ℝ) :
    (∫ z, f (timeMap a z) ∂spacetimeVolume) = a⁻¹ * ∫ z in slab a, f z := by
  rw [(onSlab ha).integral_comp (homeomorph ha).measurableEmbedding,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]
  rfl

theorem integral_comp_eq_zero {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {f : ℝ × Plane → ℝ}
    (hzero : ∀ z ∉ slab a, f z = 0) (heq : (∫ z, f z ∂spacetimeVolume) = 0) :
    (∫ z, f (timeMap a z) ∂spacetimeVolume) = 0 := by
  have hs : (∫ z in spacetimeSlab, f z) = ∫ z in slab a, f z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_slab 1).measurableSet
      (slab_subset ha₁) (fun z hz => hzero z hz.2)
  rw [integral_comp ha, ← hs]
  change a⁻¹ * (∫ z, f z ∂spacetimeVolume) = 0
  rw [heq, mul_zero]

end EulerLean.Euler.PositiveTimeDilationMeasure
