import EulerLean.Patch.SourceMeanCenter
import EulerLean.Patch.IntegratedAdaptedTimeCost

/-!
# The actual integrable source cost for the support barrier

Source: the coefficient primitive following (7.9), PDF page 80.
The defect uses the literal arithmetic mean of the actual centroids and
its derivative. Its measurability comes from actual transport; the true
source budget bounds the integral of k+H uniformly in physical time.
No integral of the rotation alone is introduced.
-/

noncomputable section
namespace EulerLean.Patch.SourceSupportCost

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cost (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (A B H Ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
    (PrescribedExteriorTransport.sourceDefect ε μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t) (Ω t) (deriv Ω t)

/-- All coefficient measurability and integral bounds are derived from
actual transport and the legitimate source coefficient budget. -/
theorem integrable_and_bound {T η ell C0 : ℝ} (hT : 0 < T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hTη : T ≤ η ^ (-1 / 2 : ℝ)) (hell : 0 < ell) (hC0 : 0 ≤ C0)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, Integrable (μ₀ i) volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S)
    (A B H : ℝ → ℝ)
    (hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0) :
    let k := cost η ε μ V A B H Ω
    Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t) ∧
      Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∫ t in 0..T, k t + H t) ≤ (1 + C0) ^ 2 + C0 := by
  let W := fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
    (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)
  have hw := (SourceMeanCenter.transported_source_data ε hT hell hflow htransport h1 hc hμ hu hU hspeed
    hsep hΩ hS hV hgraph).2.2.2.aestronglyMeasurable
  have ha0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hA0 t ht
  have hb0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ B t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hB0 t ht
  have hh0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht
  have hw0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ W t :=
    Eventually.of_forall fun _ => NNReal.coe_nonneg _
  have hk := IntegratedAdaptedTimeCost.cost_integrable_and_integral_bound hT.le hη hη1 hTη hΩ hC0
    hA hB hH hw ha0 hb0 hh0 hw0 hbudgeti (fun t ht => by linarith [hsup t ht, hA0 t ht]) hbudget
  have hcpt := RotationCost.budget_components_integrable hA hB hH hw ha0 hb0 hh0 hw0 hbudgeti
  have hHi : Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)) := hcpt.2.2.1
  have hHle : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), H t ≤ RotationCost.budget A B H W Ω t := by
    filter_upwards [ha0, hb0, hw0] with t hat hbt hwt
    dsimp only [RotationCost.budget]
    nlinarith [sq_nonneg (H t), abs_nonneg (deriv Ω t)]
  have hHint : (∫ t in 0..T, H t) ≤ C0 :=
    (intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hHi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hbudgeti) hHle).trans hbudget
  have hKint : (∫ t in 0..T, cost η ε μ V A B H Ω t) ≤ (1 + C0) ^ 2 := by
    have hp := Real.rpow_le_one hη.le hη1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + C0 by linarith)
    have hh := (hk.2.2 T ⟨hT.le, le_rfl⟩).2
    change (∫ t in 0..T, cost η ε μ V A B H Ω t) ≤ _ at hh
    nlinarith
  refine ⟨hk.1, hHi, hk.2.1, hk.1.add hHi, ?_⟩
  rw [intervalIntegral.integral_add (f := cost η ε μ V A B H Ω) (g := H)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hk.1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hHi)]
  exact add_le_add hKint hHint

end EulerLean.Patch.SourceSupportCost
