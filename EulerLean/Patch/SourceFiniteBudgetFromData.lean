import EulerLean.Patch.SourceCoefficientMeasurability
import EulerLean.Patch.ExtendedSourceRotationBudget

/-!
# Genuine finite source budgets from the actual field and density data

Actual joint density measurability, AC rotation and local smoothness on
the closed moving tubes derive every coefficient's AE measurability.
The genuine extended supremum-plus-lintegral bound then supplies actual
temporal L1, a bounded real instantaneous supremum and the SAME numerical
source bound, before any real integral or supremum is used quantitatively.

Every prefix uses the ORIGINAL density, field, mean and its global
derivative. No support stop, centroid continuity or AC, coefficient
measurability, original velocity regularity or numerical PDE estimate is
assumed. The extended finite budget is the legitimate source hypothesis;
this module does not infer that bound from dynamics.
-/

noncomputable section
namespace EulerLean.Patch.SourceFiniteBudgetFromData

open Set Filter MeasureTheory ClusterCorrectedTransport
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem bounds_of_data {r T C0 : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hC0 : 0 ≤ C0)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x,
      x ∈ Metric.closedBall (centers μ j t) (2 * r) → (t, x) ∈ S)
    (hBudget : ExtendedSourceRotationBudget.total T r ε μ V Ω ≤ ENNReal.ofReal C0) :
    Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      BddAbove (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) T) ∧
      SourceRotationBudget.total T r ε μ V Ω ≤ C0 ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t + |Ω t| ≤ C0) ∧
      0 ≤ (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ∧
      (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0 := by
  obtain ⟨_, _, _, _, _, _, _, hm⟩ :=
    SourceCoefficientMeasurability.source_data_aestronglyMeasurable hr hT ε hμ hΩ hS hV hTube
  exact ExtendedSourceRotationBudget.bounds_of_total hT hC0 ε μ V Ω hm hBudget

theorem bounds_on_every_prefix_of_data {r T C0 : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hC0 : 0 ≤ C0) (ε : ι → ℝ)
    {μ : ι → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x,
      x ∈ Metric.closedBall (centers μ j t) (2 * r) → (t, x) ∈ S)
    (hBudget : ExtendedSourceRotationBudget.total T r ε μ V Ω ≤ ENNReal.ofReal C0) :
    ∀ τ ∈ Icc (0 : ℝ) T,
      Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
          ((volume : Measure ℝ).restrict (Icc 0 τ)) ∧
        BddAbove (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) τ) ∧
        SourceRotationBudget.total τ r ε μ V Ω ≤ C0 ∧
        (∀ t ∈ Icc (0 : ℝ) τ,
          SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t + |Ω t| ≤ C0) ∧
        0 ≤ (∫ t in 0..τ, LiteralNormSourceSupport.budget r ε μ V Ω t) ∧
        (∫ t in 0..τ, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0 := by
  obtain ⟨_, _, _, _, _, _, _, hm⟩ :=
    SourceCoefficientMeasurability.source_data_aestronglyMeasurable hr hT ε hμ hΩ hS hV hTube
  exact ExtendedSourceRotationBudget.bounds_on_every_prefix hT hC0 ε μ V Ω hm hBudget

end EulerLean.Patch.SourceFiniteBudgetFromData
