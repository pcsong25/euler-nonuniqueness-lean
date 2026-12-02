import EulerLean.Patch.NeutralPairSourceNorms
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Restricting the SAME literal neutral-pair coefficients and budget

Source: the common stopped interval in Section7.2. All center paths,
densities, maps and exterior fields remain their original globally defined
functions. In particular the literal open-union norms and their frozen
point directions are unchanged on restriction. Actual local smoothness
and AC centers prove whole-budget L1; nonnegativity then bounds every
partial integral by the SAME caller's delta, including at time zero.

The actual-flow wrapper derives the required centroid regularity from
the original transport and retains the genuine RLF, transport and joint
measurability on the restricted interval. Standard speed, continuity,
Osgood, tube and separation restrictions are already supplied by
IntervalFlowRestriction or ordinary domain inclusion; no modified field,
new cost threshold or stopped support conclusion is introduced here.
-/

noncomputable section
namespace EulerLean.Patch.SourceNeutralPairRestriction

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem budget_nonneg (r : ℝ) (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) :
    0 ≤ NeutralPairSourceNorms.budget r b V t := by
  have hn := NeutralPairSourceNorms.norms_nonneg r b V t
  exact add_nonneg (add_nonneg (add_nonneg hn.1 hn.2.1) hn.2.2) (sq_nonneg _)

/-- The actual literal budget is integrable from the original smooth
field and AC centers, before comparison of real interval integrals. -/
theorem budget_restrict {r T τ ell δ : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hell : 0 < ell)
    (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    {b : Fin 2 → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖b 0 t - b 1 t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) (2 * r) → (t, x) ∈ S)
    (hbudget : (∫ t in 0..T, NeutralPairSourceNorms.budget r b V t) ≤ δ) :
    Integrable (NeutralPairSourceNorms.budget r b V) ((volume : Measure ℝ).restrict (Icc 0 τ)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 τ)), 0 ≤ NeutralPairSourceNorms.budget r b V t) ∧
      0 ≤ (∫ t in 0..τ, NeutralPairSourceNorms.budget r b V t) ∧
      (∫ t in 0..τ, NeutralPairSourceNorms.budget r b V t) ≤ δ := by
  have hi := (NeutralPairSourceNorms.norms_measurable_and_integrable hr hT hell hb hsep hS hV hTube).2.2.2
  exact IntervalFlowRestriction.nonneg_budget_restrict hτ hτT hi
    (Eventually.of_forall (budget_nonneg r b V)) hbudget

/-- Actual-data restriction, with no supplied centroid-AC or budget-L1
certificate. The maps/densities/exterior and ALL literal coefficients
in the conclusion are the original functions, not chosen replacements. -/
theorem transported_budget_restrict {r T τ ell δ : ℝ} (hr : 0 < r) (hT : 0 < T) (hell : 0 < ell)
    (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, Integrable (μ₀ i) volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (hbudget : (∫ t in 0..T, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ) :
    Flow.IsInvertibleRegularLagrangianFlowOn τ u X Y ∧
      (∀ i, Flow.ExactTransportOn τ (μ i) (μ₀ i) X) ∧
      (∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
        (((volume : Measure ℝ).restrict (Icc 0 τ)).prod (volume : Measure Plane))) ∧
      AEStronglyMeasurable (Function.uncurry u)
        (((volume : Measure ℝ).restrict (Icc 0 τ)).prod (volume : Measure Plane)) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, ∀ x, ‖u t x‖ ≤ U) ∧
      ContinuousOn (NeutralPairSourceNorms.spatialNorm r (centers μ) V) (Icc (0 : ℝ) τ) ∧
      ContinuousOn (NeutralPairSourceNorms.materialNorm r (centers μ) V) (Icc (0 : ℝ) τ) ∧
      ContinuousOn (NeutralPairSourceNorms.hessianNorm r (centers μ) V) (Icc (0 : ℝ) τ) ∧
      Integrable (NeutralPairSourceNorms.budget r (centers μ) V) ((volume : Measure ℝ).restrict (Icc 0 τ)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 τ)),
        0 ≤ NeutralPairSourceNorms.budget r (centers μ) V t) ∧
      0 ≤ (∫ t in 0..τ, NeutralPairSourceNorms.budget r (centers μ) V t) ∧
      (∫ t in 0..τ, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ := by
  have hb (i : Fin 2) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (h1 i) (hc i) (hμ i) hu hU hspeed).2.1
  have hcont := NeutralPairSourceNorms.norms_continuous hr hT.le hell hb hsep hS hV hTube
  have hcost := budget_restrict hr hT.le hell hτ hτT hb hsep hS hV hTube hbudget
  have hsubset : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτT
  exact ⟨hflow.restrict hτ hτT, fun i => (htransport i).restrict hτT,
    fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) hτT,
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict hu hτT,
    IntervalFlowRestriction.speed_restrict hspeed hτT,
    hcont.1.mono hsubset, hcont.2.1.mono hsubset, hcont.2.2.mono hsubset,
    hcost.1, hcost.2.1, hcost.2.2.1, hcost.2.2.2⟩

end EulerLean.Patch.SourceNeutralPairRestriction
