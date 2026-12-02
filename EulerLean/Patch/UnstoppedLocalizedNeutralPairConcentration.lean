import EulerLean.Patch.GoodPrefixNeutralPairConcentration
import EulerLean.Patch.InitialPairGeometryInterval
import EulerLean.Patch.RestartedPairGeometryExtension

/-!
# Actual neutral-pair concentration without a supplied stopped interval

Source: Lemma 3.3, PDF page25, and its simultaneous improvement on page81.
The initial short good interval is constructed from local physical speed.
Actual L1-limit carrier closure makes the set of good prefixes compact.
At its actual maximum, the original-flow PDE estimate improves both the
carrier and separation. A genuine restart and local-speed carrier argument
would extend any maximum smaller than the original endpoint. Hence the
same full concentration and ORIGINAL-velocity centroid conclusions hold
on the entire original positive interval.

No future support/separation, original global continuity/speed/Osgood,
centroid continuity, crossing, initial good interval, compactness/closure,
restart extension or PDE estimate is supplied as an oracle. The initial
certificates and literal strict-past source budget remain explicit here.
The zero-length and literal initial-rearrangement wrappers are separate.
-/

noncomputable section
namespace EulerLean.Patch.UnstoppedLocalizedNeutralPairConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) (hrl : r ≤ ellMinus / 32) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C ≥ 1,
      C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 ∧
      ∀ {η δ T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hδ : 0 < δ) (_hδδ : δ ≤ δ₀) (_hT : 0 < T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      Cinit * (η * (1 + spre)) ^ 8)
    (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (_hcheck : ∀ τ ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Ico (0 : ℝ) τ, ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) →
        (∀ t ∈ Icc (0 : ℝ) τ, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀) ∧
        (∫ t in 0..τ, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
          variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
          Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
          0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
          (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
          (∀ᵐ x ∂(volume : Measure Plane),
            x ∉ Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
          SourceEssentialSupport.essentialSupport (μ i t) ⊆
            Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
          C * SupportScale.polynomialRadius η (spre + t) < R / 2 ∧
          (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0)) ∧
        ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
        C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + NeutralPairSourceNorms.hessianNorm r (centers μ) V t)) := by
  obtain ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, ηs, hηs, hηs1, hηsR,
      C, hC, hUniform, hGood⟩ :=
    GoodPrefixNeutralPairConcentration.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  obtain ⟨ηi, hηi, _, hInitialSmall⟩ := SupportScale.exists_threshold hCinit hR
  let η₀ := min ηs ηi
  have hη₀ : 0 < η₀ := lt_min hηs hηi
  have hUniform' : C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 := by
    have hsq : η₀ ^ 2 ≤ ηs ^ 2 := pow_le_pow_left₀ hη₀.le (min_le_left _ _) 2
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (zero_le_one.trans hC)) hδ₀.le).trans hUniform
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀,
    (min_le_left _ _).trans_lt hηs1, (min_le_left _ _).trans_lt hηsR, C, hC, hUniform', ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hinitSep
    V hfield S hS hV hdiv hTube hcheck
  have hηstop : η < ηs := hηη.trans_le (min_le_left _ _)
  have hηinitial : η < ηi := hηη.trans_le (min_le_right _ _)
  have hInitialRadius : Cinit * SupportScale.polynomialRadius η spre < R :=
    hInitialSmall η hη hηinitial spre hpre (by linarith only [htime, hT.le])
  have hInitialNonneg : 0 ≤ Cinit * SupportScale.polynomialRadius η spre := by
    unfold SupportScale.polynomialRadius
    positivity
  obtain ⟨τ₀, hτ₀, hG₀, _⟩ := InitialPairGeometryInterval.exists_positive_goodTime
    hT ⟨hInitialNonneg, hInitialRadius⟩ hRr hMinus hOrder hflow htransport h1 hTop hpos hmass
    hinitSupport hinitSep V hfield hS hV hTube
  let G := ClosedTransportedPairGeometry.goodTimes T R ellMinus ellPlus μ
  have hCompact : IsCompact G := ClosedTransportedPairGeometry.isCompact_goodTimes
    hR.le hflow htransport h1 hTop hmass
  obtain ⟨τ, hτGood, hmax⟩ := hCompact.exists_isMaxOn ⟨τ₀, hG₀⟩ continuous_subtype_val.continuousOn
  have hτpos : 0 < (τ : ℝ) := hτ₀.trans_le (hmax hG₀)
  have hscope {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (τ : ℝ)) : t ∈ Icc (0 : ℝ) T :=
    ⟨ht.1, ht.2.trans τ.property.2⟩
  have hτtime : spre + (τ : ℝ) ≤ η ^ (-1 / 2 : ℝ) := by linarith only [htime, τ.property.2]
  have hImproved := hGood hη hηstop hδ hδδ hτpos hpre hτtime μ μ₀
    (hflow.restrict hτpos.le τ.property.2) (fun i => (htransport i).restrict τ.property.2)
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport
    (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) τ.property.2)
    (fun t ht => (hτGood t ht).1) (fun t ht => (hτGood t ht).2) hinitSep
    V (fun t ht => hfield t (hscope ht)) hS hV hdiv (fun t ht => hTube t (hscope ht))
    (fun σ hσ hpast => hcheck σ ⟨hσ.1, hσ.2.trans τ.property.2⟩ hpast)
  have hτeq : (τ : ℝ) = T := by
    apply le_antisymm τ.property.2
    by_contra hn
    have hτT : (τ : ℝ) < T := lt_of_not_ge hn
    have hEndpoint := hImproved.1 (τ : ℝ) ⟨hτpos.le, le_rfl⟩
    have hHalf (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (centers μ i τ) (R / 2) → μ i τ x = 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hh⟩ := hEndpoint.1 i
      exact hh
    have hSepEnd : ellMinus / 2 < ‖separation μ τ‖ ∧ ‖separation μ τ‖ < 2 * ellPlus :=
      ⟨hEndpoint.2.2.2.1, hEndpoint.2.2.2.2⟩
    have hStart (i : Fin 2) (x : Plane) (hx : x ∈ Metric.closedBall (centers μ i τ) r) :
        ((τ : ℝ), x) ∈ S :=
      hTube τ τ.property i x (Metric.closedBall_subset_closedBall (by linarith only [hr]) hx)
    obtain ⟨ε, hε, hεT, hExt⟩ := RestartedPairGeometryExtension.exists_extension
      τ.property hτT hR hRr hflow htransport h1 hTop hpos hmass hHalf hSepEnd
      hS hV.continuousOn hStart hfield
    let τ' : Icc (0 : ℝ) T := ⟨(τ : ℝ) + ε, by linarith only [τ.property.1, hε], hεT⟩
    have hG' : τ' ∈ G := by
      intro t ht
      by_cases hbefore : t ≤ (τ : ℝ)
      · exact hτGood t ⟨ht.1, hbefore⟩
      · have hh := hExt t ⟨(lt_of_not_ge hbefore).le, ht.2⟩
        exact ⟨fun i => (hh.1 i).2, hh.2.1.le, hh.2.2.le⟩
    have hbad : (τ : ℝ) + ε ≤ (τ : ℝ) := hmax hG'
    linarith only [hbad, hε]
  simpa only [hτeq] using hImproved

end EulerLean.Patch.UnstoppedLocalizedNeutralPairConcentration
