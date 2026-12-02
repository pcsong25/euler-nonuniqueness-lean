import EulerLean.Patch.Lemma33
import EulerLean.Patch.FiniteSourceBudgetRestriction

/-!
# Lemma 3.3 with the manuscript's finite whole-interval budget

The source finite Lebesgue integral of the nonnegative actual cost is
represented by genuine interval integrability AND its numerical bound.
An unguarded totalized Bochner integral alone would not express finiteness.
The proved positive-budget restriction supplies the same caller delta
on every prefix, including zero, without any future separation premise.
The named source theorem then applies with all constants unchanged.
-/

noncomputable section
namespace EulerLean.Patch

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem lemma_3_3_of_finite_budget {r ellMinus ellPlus A₀ Cinit : ℝ}
    (hr : 0 < r) (hMinus : 0 < ellMinus) (hOrder : ellMinus ≤ ellPlus)
    (hrl : r ≤ ellMinus / 32) (hA₀ : 1 ≤ A₀) (hCinit : 1 ≤ Cinit) :
    ∃ δ₀ > 0, ∃ C ≥ 1, ∃ η₀ > 0, η₀ < 1 ∧
      C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 ∧
      ∀ {η δ T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀)
        (_hδ : 0 < δ) (_hδδ : δ ≤ δ₀) (_hT : 0 ≤ T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
        (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
        {u X Y : ℝ → Plane → Plane}
        (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
        (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
        (_hμ₀ : ∀ i, AEMeasurable (μ₀ i) volume)
        (_hrearrangement : ∀ i,
          Measure.map (μ₀ i) volume = Measure.map (DiskDensity.density η) volume)
        (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
        (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
          Cinit * (η * (1 + spre)) ^ 8)
        (_hinitSupport : ∀ i, SourceEssentialSupport.essentialSupport (μ₀ i) ⊆
          Metric.ball (∫ y : Plane, μ₀ i y • y) (Cinit * SupportScale.polynomialRadius η spre))
        (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
        (V : ℝ → Plane → Plane)
        (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
          u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
        {S : Set (ℝ × Plane)} (_hS : IsOpen S)
        (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
        (_hdiv : ∀ p ∈ S,
          LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
        (_hcurl : ∀ p ∈ S, PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2) = 0)
        (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
          x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
        (_hsup : ∀ t ∈ Icc (0 : ℝ) T,
          NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀)
        (_hBudget : IntervalIntegrable (NeutralPairSourceNorms.budget r (centers μ) V) volume 0 T)
        (_hCost : (∫ t in 0..T, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
        (∀ t ∈ Icc (0 : ℝ) T,
          (∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
            variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
            Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
            0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
            (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
            SourceEssentialSupport.essentialSupport (μ i t) ⊆
              Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
            Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ⊆
              Metric.ball (centers μ i t) r ∧
            C * SupportScale.polynomialRadius η (spre + t) < r) ∧
          ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
          C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 ∧
          ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) ∧
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
          HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
          ‖deriv (centers μ i) t + kernel (separation μ t) - V t (centers μ i t)‖ ≤
            C * η ^ 2 * (1 + NeutralPairSourceNorms.hessianNorm r (centers μ) V t)) := by
  obtain ⟨δ₀, hδ₀, C, hC, η₀, hη₀, hη01, hQuarter, hMain⟩ :=
    lemma_3_3 hr hMinus hOrder hrl hA₀ hCinit
  refine ⟨δ₀, hδ₀, C, hC, η₀, hη₀, hη01, hQuarter, ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    hμ₀ hrearrangement hinit hinit24 hinitSupport hμ hinitSep V hfield S hS hV hdiv hcurl hTube
    hsup hBudget hCost
  have hi : Integrable (NeutralPairSourceNorms.budget r (centers μ) V)
      ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hBudget
  have hp := FiniteSourceBudgetRestriction.all_prefixes hi hsup hCost
  exact hMain hη hηη hδ hδδ hT hpre htime μ μ₀ hflow htransport
    hμ₀ hrearrangement hinit hinit24 hinitSupport hμ hinitSep V hfield hS hV hdiv hcurl hTube
    (fun τ hτ _hpast => ⟨(hp τ hτ).1, (hp τ hτ).2.2.2.2⟩)

end EulerLean.Patch
