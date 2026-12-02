import EulerLean.Patch.RearrangedNeutralPairConcentration
import EulerLean.Euler.PlanarConvection

/-!
# Lemma 3.3: concentration and separation of a neutral pair

Source: arXiv:2610.40553v1, PDF page25; proof on pages80--81. All
quantitative constants precede every duration, density, flow and exterior
field. The initial data are literal normalized-disk rearrangements with
true OPEN essential support. Actual transport supplies every initial
norm, value, mass and compact representative needed by the proof.

The density functions use their ordinary jointly AE measurable spacetime
representatives. The velocity is the physical representative satisfying
the displayed source decomposition pointwise. This theorem does not
claim invariance under arbitrary nonmeasurable spacetime null-set
modifications, or replace that decomposition by a product-AE assertion.
The exterior field is genuinely jointly smooth on an open neighborhood
of the closed moving tubes. Its actual divergence and curl vanish there.
The proof works in the stronger class without the curl hypothesis.

The numerical budget may be checked on each closed prefix whose past
separation is strict, as allowed in the manuscript. No global original
velocity regularity, speed, canonical-total-vorticity hypothesis, future
carrier/separation, moment law, or concentration estimate is supplied.
The internal stopping radius is absent from the public source statement.
-/

noncomputable section
namespace EulerLean.Patch

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem lemma_3_3 {r ellMinus ellPlus A₀ Cinit : ℝ}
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
        (_hcheck : ∀ τ ∈ Icc (0 : ℝ) T,
          (∀ t ∈ Ico (0 : ℝ) τ,
            ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) →
          (∀ t ∈ Icc (0 : ℝ) τ, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀) ∧
          (∫ t in 0..τ, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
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
  obtain ⟨R, hR, hRr, _, δ₀, hδ₀, _, η₀, hη₀, hη01, _, C, hC, hQuarter, hMain⟩ :=
    RearrangedNeutralPairConcentration.exists_constants hr hMinus hOrder hrl
      (zero_le_one.trans hA₀) (zero_le_one.trans hCinit)
  refine ⟨δ₀, hδ₀, C, hC, η₀, hη₀, hη01, hQuarter, ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    hμ₀ hrearrangement hinit hinit24 hinitSupport hμ hinitSep V hfield S hS hV hdiv _hcurl hTube hcheck
  have hclosed (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0 := by
    have hp := SourceInitialRearrangement.initial_properties hη (hμ₀ i) (hrearrangement i)
    filter_upwards [SourceEssentialSupport.ae_zero_outside (hp.1 1).aestronglyMeasurable hp.2.1]
      with x hx
    intro hout
    apply hx
    exact fun hin => hout (Metric.ball_subset_closedBall (hinitSupport i hin))
  have hp := hMain hη hηη hδ hδδ hT hpre htime μ μ₀ hflow htransport
    hμ₀ hrearrangement hinit hinit24 hclosed hμ hinitSep V hfield hS hV hdiv hTube hcheck
  constructor
  · intro t ht
    refine ⟨?_, (hp.1 t ht).2⟩
    intro i
    obtain ⟨hI, hD, hID, hi24, hM0, hM24, _, hEss, hSmall, _⟩ := (hp.1 t ht).1 i
    have hRadius : C * SupportScale.polynomialRadius η (spre + t) < r :=
      hSmall.trans ((half_lt_self hR).trans hRr)
    exact ⟨hI, hD, hID, hi24, hM0, hM24, hEss,
      Metric.ball_subset_ball hRadius.le, hRadius⟩
  · filter_upwards [hp.2] with t ht
    intro i
    refine ⟨(ht i).1, ?_⟩
    have heq : deriv (centers μ i) t + kernel (separation μ t) - V t (centers μ i t) =
        deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i := by
      rw [NeutralPairSourceNorms.sourcePointVelocity_eq]
      change deriv (centers μ i) t + kernel (separation μ t) - V t (centers μ i t) =
        deriv (centers μ i) t - (-kernel (separation μ t) + V t (centers μ i t))
      abel
    rw [heq]
    exact (ht i).2

end EulerLean.Patch
