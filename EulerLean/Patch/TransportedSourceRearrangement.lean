import EulerLean.Patch.SourceInitialRearrangement

/-!
# Every-time source rearrangement from actual transport

Source: the rearrangement premise of Lemma 3.2, PDF page 24. At each
physical time the actual measurable MP inverse gives the Eulerian
formula for the SAME density. Composition with that inverse preserves
the entire pushforward measure of its real values, even though planar
Lebesgue measure is infinite. Primary mathlib `IdentDistrib` then supplies
the actual norm and integral conclusions.

No positive-time normalization, velocity regularity, speed bound,
compactness, or extra current measurability is needed. In particular the
closed interval includes zero length. Spatial exceptional sets may
depend on the queried time; no common all-time spatial set is asserted.
This does not construct a flow or prove a concentration estimate.
-/

noncomputable section
namespace EulerLean.Patch.TransportedSourceRearrangement

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The actual MP inverse transfers the full distribution of the
initial density, without any finiteness assumption on the base measure. -/
theorem identDistrib_of_inverse {X Y : Plane → Plane}
    (hinverse : Flow.IsAEMeasurePreservingInverse X Y) {μ μ₀ : Plane → ℝ}
    (htransport : ∀ᵐ x ∂(volume : Measure Plane), μ (X x) = μ₀ x)
    (hμ₀ : AEMeasurable μ₀ volume) : IdentDistrib μ μ₀ volume volume := by
  have hY := hinverse.inverse_measurePreserving
  have he : μ =ᵐ[volume] μ₀ ∘ Y := (hinverse.transport_iff μ μ₀).mp htransport
  have hcomp : AEMeasurable (μ₀ ∘ Y) volume :=
    hμ₀.comp_quasiMeasurePreserving hY.quasiMeasurePreserving
  have hmap : Measure.map (μ₀ ∘ Y) volume = Measure.map μ₀ volume := by
    have hm : AEMeasurable μ₀ (Measure.map Y volume) := by
      rw [hY.map_eq]
      exact hμ₀
    calc
      _ = Measure.map μ₀ (Measure.map Y volume) :=
        (AEMeasurable.map_map_of_aemeasurable hm hY.measurable.aemeasurable).symm
      _ = _ := congrArg (Measure.map μ₀) hY.map_eq
  exact ⟨hcomp.congr he.symm, hμ₀, (Measure.map_congr he).trans hmap⟩

theorem identDistrib_at {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X) (hμ₀ : AEMeasurable μ₀ volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : IdentDistrib (μ t) μ₀ volume volume :=
  identDistrib_of_inverse (hflow.inverse_at t ht) (htransport t ht) hμ₀

theorem map_eq_disk_at {T η : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X) (hμ₀ : AEMeasurable μ₀ volume)
    (hmap : Measure.map μ₀ volume = Measure.map (DiskDensity.density η) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measure.map (μ t) volume = Measure.map (DiskDensity.density η) volume :=
  (identDistrib_at hflow htransport hμ₀ ht).map_eq.trans hmap

/-- All current source density certificates follow at EVERY closed
physical time from literal initial rearrangement and the SAME RLF.
No current norm, value bound, mass or rearrangement certificate is an input. -/
theorem properties_at_every_time {T η : ℝ} (hη : 0 < η)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X) (hμ₀ : AEMeasurable μ₀ volume)
    (hmap : Measure.map μ₀ volume = Measure.map (DiskDensity.density η) volume) :
    ∀ t ∈ Icc (0 : ℝ) T,
      AEMeasurable (μ t) volume ∧
      Measure.map (μ t) volume = Measure.map μ₀ volume ∧
      Measure.map (μ t) volume = Measure.map (DiskDensity.density η) volume ∧
      (∀ p : ℝ≥0∞, MemLp (μ t) p volume) ∧
      (∀ p : ℝ≥0∞, eLpNorm (μ t) p volume = eLpNorm μ₀ p volume ∧
        eLpNorm (μ t) p volume = eLpNorm (DiskDensity.density η) p volume) ∧
      (∫ x : Plane, μ t x) = 1 ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ t x) ∧
      (∀ᵐ x ∂(volume : Measure Plane), μ t x ≤ (Real.pi * η ^ 2)⁻¹) := by
  intro t ht
  have hd := identDistrib_at hflow htransport hμ₀ ht
  have hdisk := hd.map_eq.trans hmap
  have hp := SourceInitialRearrangement.initial_properties hη hd.aemeasurable_fst hdisk
  refine ⟨hd.aemeasurable_fst, hd.map_eq, hdisk, hp.1, ?_, hp.2.2.2, hp.2.1, hp.2.2.1⟩
  intro p
  exact ⟨hd.eLpNorm_eq p,
    SourceInitialRearrangement.eLpNorm_eq_disk hd.aemeasurable_fst hdisk p⟩

end EulerLean.Patch.TransportedSourceRearrangement
