import EulerLean.Patch.SourceInitialRearrangement
import EulerLean.Patch.VarianceConcentration

/-!
# Compact initial data from the literal source rearrangement

Source: Lemmas 3.2 and 3.3, PDF pages 24–25. Literal disk pushforward
equality supplies all initial Lp/value/mass certificates. An actual essential
closed-ball carrier supplies a compact indicator representative. Genuine
first and 24th moments are integrable before their values are transferred.
The centroid, variance, logarithmic deficit and centered physical moment
retain their original values; no concentration bound is assumed or proved
by rearrangement alone. The carrier radius is arbitrary, including zero.
-/

noncomputable section
namespace EulerLean.Patch.SourceRearrangedInitialData

open Set Filter MeasureTheory ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal

theorem exists_compact_data {η ρ : ℝ} (hη : 0 < η) {μ : Plane → ℝ}
    (hμ : AEMeasurable μ volume)
    (hmap : Measure.map μ volume = Measure.map (DiskDensity.density η) volume)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ y • y) ρ → μ x = 0) :
    ∃ ν : Plane → ℝ,
      ν =ᵐ[volume] μ ∧ HasCompactSupport ν ∧
      Function.support ν ⊆ Metric.closedBall (∫ y : Plane, μ y • y) ρ ∧
      (∀ p : ℝ≥0∞, MemLp ν p volume) ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ ν x) ∧
      (∀ᵐ x ∂(volume : Measure Plane), ν x ≤ (Real.pi * η ^ 2)⁻¹) ∧
      (∫ x : Plane, ν x) = 1 ∧
      Measure.map ν volume = Measure.map (DiskDensity.density η) volume ∧
      Integrable (fun x : Plane => μ x • x) volume ∧
      Integrable (fun x : Plane => ν x • x) volume ∧
      Integrable (fun x : Plane => μ x * ‖x - (∫ y : Plane, μ y • y)‖ ^ 24) volume ∧
      Integrable (fun x : Plane => ν x * ‖x - (∫ y : Plane, ν y • y)‖ ^ 24) volume ∧
      (∫ y : Plane, ν y • y) = ∫ y : Plane, μ y • y ∧
      variance ν = variance μ ∧ deficit η ν = deficit η μ ∧
      (∫ x : Plane, ν x * ‖x - (∫ y : Plane, ν y • y)‖ ^ 24) =
        ∫ x : Plane, μ x * ‖x - (∫ y : Plane, μ y • y)‖ ^ 24 := by
  obtain ⟨ν, he, hν, hc, hsupport, hνmap⟩ :=
    SourceInitialRearrangement.exists_compact_representative
      (isCompact_closedBall _ _) hμ hs
  have hp := SourceInitialRearrangement.initial_properties hη hν (hνmap.trans hmap)
  have hμp := SourceInitialRearrangement.initial_properties hη hμ hmap
  have hfirst : Integrable (fun x : Plane => μ x • x) volume :=
    CenteredDensityEstimate.integrable_weighted (hμp.1 ⊤) hs continuousOn_id
  have h24 : Integrable (fun x : Plane => μ x * ‖x - (∫ y : Plane, μ y • y)‖ ^ 24) volume :=
    CenteredDensityEstimate.integrable_weighted (hμp.1 ⊤) hs
      ((continuous_id.sub continuous_const).norm.pow 24).continuousOn
  have hcenter : (∫ y : Plane, ν y • y) = ∫ y : Plane, μ y • y :=
    integral_congr_ae (he.mono fun _ hx => by simp only [hx])
  have hfirstEq : (fun x : Plane => ν x • x) =ᵐ[volume] (fun x : Plane => μ x • x) :=
    he.mono fun _ hx => by simp only [hx]
  have h24Eq : (fun x : Plane => ν x * ‖x - (∫ y : Plane, ν y • y)‖ ^ 24) =ᵐ[volume]
      (fun x : Plane => μ x * ‖x - (∫ y : Plane, μ y • y)‖ ^ 24) :=
    he.mono fun _ hx => by simp only [hx, hcenter]
  have hvariance := VarianceConcentration.variance_deficit_congr he η
  exact ⟨ν, he, hc, hsupport, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
    hνmap.trans hmap, hfirst, hfirst.congr hfirstEq.symm, h24,
    h24.congr h24Eq.symm, hcenter, hvariance.1, hvariance.2,
    integral_congr_ae h24Eq⟩

end EulerLean.Patch.SourceRearrangedInitialData
