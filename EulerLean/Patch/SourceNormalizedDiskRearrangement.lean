import EulerLean.Euler.CanonicalSpatialFlowScaling
import EulerLean.Patch.SourceInitialRearrangement
import EulerLean.Patch.SourceLogEnergyScaling

/-!
# Actual normalized rearrangements of transported initial disks

Source PDF pages 23--24, (3.11) and Lemma 3.2. The probability component
is density d 1 mu, without a circulation divisor or moving translation.
The conjugated ORIGINAL inverse flow followed by a fixed translation is
measure preserving. Consequently an initially translated uniform disk
gives the literal source rearrangement at EVERY closed physical time.
All Lp memberships, nonnegativity, the exact disk-height cap and unit mass
then follow from that genuine pushforward equality. A later-time tag is
not asserted to remain a disk, or to have zero relative energy.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizedDiskRearrangement

open Set Filter MeasureTheory Euler CanonicalSpatialRescaling
open scoped ENNReal

def pullback (d : ℝ) (b : Plane) (F : Plane → Plane) (y : Plane) : Plane :=
  CanonicalSpatialFlowScaling.conjugate d F y - d⁻¹ • b

theorem measurePreserving_pullback {d : ℝ} (hd : 0 < d) (b : Plane)
    {F : Plane → Plane} (hF : MeasurePreserving F volume volume) :
    MeasurePreserving (pullback d b F) volume volume := by
  change MeasurePreserving (fun y => CanonicalSpatialFlowScaling.conjugate d F y-d⁻¹ • b) volume volume
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_right (volume : Measure Plane) (-(d⁻¹ • b))).comp
      (CanonicalSpatialFlowScaling.measurePreserving_conjugate hd hF)

theorem density_translated_disk {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (b : Plane) :
    density d 1 (fun x => DiskDensity.density a (x-b)) =
      fun y => DiskDensity.density (a/d) (y-d⁻¹ • b) := by
  funext y
  have he : d • (y-d⁻¹ • b) = d • y-b := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  simpa only [density, he] using
    congrFun (SourceLogEnergyScaling.disk_density hd ha) (y-d⁻¹ • b)

/-- The original inverse transport and nonsingular dilation give the
actual normalized representative before any distributional conclusion. -/
theorem transported_representation {d a T : ℝ} (hd : 0 < d) (ha : 0 < a)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htr : Flow.ExactTransportOn T μ μ₀ X) {b : Plane}
    (hinit : μ₀ =ᵐ[volume] fun x => DiskDensity.density a (x-b))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    MeasurePreserving (pullback d b (Y t)) volume volume ∧
      density d 1 (μ t) =ᵐ[volume] DiskDensity.density (a/d) ∘ pullback d b (Y t) ∧
      AEMeasurable (density d 1 (μ t)) volume := by
  have hi := hflow.inverse_at t ht
  have hμ : μ t =ᵐ[volume] μ₀ ∘ Y t := (hi.transport_iff (μ t) μ₀).mp (htr t ht)
  have he : μ t =ᵐ[volume] fun x => DiskDensity.density a (Y t x-b) := by
    filter_upwards [hμ, hi.inverse_measurePreserving.quasiMeasurePreserving.ae hinit] with x hx hx0
    exact hx.trans hx0
  have hMP := measurePreserving_pullback hd b hi.inverse_measurePreserving
  have hn : density d 1 (μ t) =ᵐ[volume]
      DiskDensity.density (a/d) ∘ pullback d b (Y t) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae he]
      with y hy
    change d^2/1 * μ t (d • y) =
      DiskDensity.density (a/d) (d⁻¹ • Y t (d • y)-d⁻¹ • b)
    rw [hy]
    have he' := congrFun (SourceLogEnergyScaling.disk_density hd ha)
      (d⁻¹ • (Y t (d • y)-b))
    have hc : d • (d⁻¹ • (Y t (d • y)-b)) = Y t (d • y)-b := by
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    change d^2/1 * DiskDensity.density a (d • (d⁻¹ • (Y t (d • y)-b))) = _ at he'
    rw [hc] at he'
    simpa only [smul_sub] using he'
  exact ⟨hMP, hn,
    ((DiskDensity.measurable_density (a/d)).comp hMP.measurable).aemeasurable.congr hn.symm⟩

theorem rearrangement_at {d a T : ℝ} (hd : 0 < d) (ha : 0 < a)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htr : Flow.ExactTransportOn T μ μ₀ X) {b : Plane}
    (hinit : μ₀ =ᵐ[volume] fun x => DiskDensity.density a (x-b))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (density d 1 (μ t)) volume ∧
      Measure.map (density d 1 (μ t)) volume = Measure.map (DiskDensity.density (a/d)) volume := by
  obtain ⟨hMP, he, hm⟩ := transported_representation hd ha hflow htr hinit t ht
  refine ⟨hm, (Measure.map_congr he).trans ?_⟩
  rw [← Measure.map_map (DiskDensity.measurable_density (a/d)) hMP.measurable, hMP.map_eq]

theorem properties_at {d a T : ℝ} (hd : 0 < d) (ha : 0 < a)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htr : Flow.ExactTransportOn T μ μ₀ X) {b : Plane}
    (hinit : μ₀ =ᵐ[volume] fun x => DiskDensity.density a (x-b))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∀ p : ℝ≥0∞, MemLp (density d 1 (μ t)) p volume) ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ density d 1 (μ t) y) ∧
      (∀ᵐ y ∂(volume : Measure Plane), density d 1 (μ t) y ≤ (Real.pi * (a/d)^2)⁻¹) ∧
      (∫ y : Plane, density d 1 (μ t) y) = 1 := by
  have hR := rearrangement_at hd ha hflow htr hinit t ht
  exact SourceInitialRearrangement.initial_properties (div_pos ha hd) hR.1 hR.2

end EulerLean.Patch.SourceNormalizedDiskRearrangement
