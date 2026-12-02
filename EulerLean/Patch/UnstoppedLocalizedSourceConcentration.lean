import EulerLean.Patch.LocalizedStoppedSourceConcentration
import EulerLean.Patch.TransportedClusterCarrierGeometry
import EulerLean.Patch.RightRestartClusterCarrier
import EulerLean.Patch.SourceFiniteBudgetFromData
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Actual general concentration without a supplied support stop

Source: Lemma3.2, PDF page24, and the support improvement on page80.
Actual initial local speed constructs a positive good carrier prefix.
Genuine strong-L1 carrier closure makes its good-time set compact.
At the actual maximum the same original-flow PDE estimate improves the
carrier to half its radius. The actual restarted flow and local speed
would give a strictly larger good prefix unless that maximum is T.

The global budget is a genuine extended supremum plus nonnegative
lintegral. Actual coefficient measurability is derived from the density,
AC rotation and smooth exterior data; finiteness therefore supplies
true L1 and the SAME numerical bound on EVERY prefix before the PDE
estimate is invoked. No totalized-real-integral restriction is used.

All quantitative constants precede every actual datum and qualitative
local speed. Original densities, fields, maps, Omega, mean and GLOBAL
derivatives are unchanged on restriction. Whole-interval center
separation is the source hypothesis. No future carrier, original global
field regularity, speed, centroid AC, first hit, coefficient measurability,
auxiliary flow, variance, moment or support conclusion is supplied.
Positive time and initial analytic certificates remain explicit here.
-/

noncomputable section
namespace EulerLean.Patch.UnstoppedLocalizedSourceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R = r / 4 ∧ R < r / 2 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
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
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hbudget : ExtendedSourceRotationBudget.total T r ε μ V Ω ≤ ENNReal.ofReal C0),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
        variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
        C * SupportScale.polynomialRadius η (spre + t) ≤
          C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) ∧
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < R / 2 ∧
        SourceEssentialSupport.essentialSupport (μ i t) ⊆
          Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
        C * SupportScale.polynomialRadius η (spre + t) < R / 2 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V t)) := by
  obtain ⟨R, hR, hReq, hRhalf, ηp, hηp, hηp1, C, hC, hStopped⟩ :=
    LocalizedStoppedSourceConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  have hRr : R < r := hRhalf.trans (half_lt_self hr)
  obtain ⟨ηi, hηi, _, hInitialSmall⟩ := SupportScale.exists_threshold hCinit hR
  let η₀ := min ηp ηi
  have hη₀ : 0 < η₀ := lt_min hηp hηi
  refine ⟨R, hR, hReq, hRhalf, η₀, hη₀, (min_le_left _ _).trans_lt hηp1, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hsep
    V hfield S hS hV hdiv hTube Ω hΩ hbudget
  have hηstop : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηinitial : η < ηi := hηη.trans_le (min_le_right _ _)
  have hInitialRadius : Cinit * SupportScale.polynomialRadius η spre < R :=
    hInitialSmall η hη hηinitial spre hpre (by linarith only [htime, hT.le])
  have hInitialNonneg : 0 ≤ Cinit * SupportScale.polynomialRadius η spre := by
    unfold SupportScale.polynomialRadius
    positivity
  have hBudgets := SourceFiniteBudgetFromData.bounds_on_every_prefix_of_data
    hr hT.le hC0 ε hμ hΩ hS hV hTube hbudget
  obtain ⟨τ₀, hτ₀, hG₀, _⟩ := TransportedClusterCarrierGeometry.exists_positive_goodTime
    hT ⟨hInitialNonneg, hInitialRadius⟩ hRr ε hflow htransport h1 hTop hpos hmass
    hinitSupport V hfield hS hV hTube
  let G := TransportedClusterCarrierGeometry.goodTimes T R μ
  have hCompact : IsCompact G := TransportedClusterCarrierGeometry.isCompact_goodTimes
    hR.le hflow htransport h1 hTop hmass
  obtain ⟨τ, hτGood, hmax⟩ := hCompact.exists_isMaxOn ⟨τ₀, hG₀⟩ continuous_subtype_val.continuousOn
  have hτpos : 0 < (τ : ℝ) := hτ₀.trans_le (hmax hG₀)
  have hscope {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (τ : ℝ)) : t ∈ Icc (0 : ℝ) T :=
    ⟨ht.1, ht.2.trans τ.property.2⟩
  have hτtime : spre + (τ : ℝ) ≤ η ^ (-1 / 2 : ℝ) := by linarith only [htime, τ.property.2]
  obtain ⟨_, _, _, hsupτ, _, hbudgetτ⟩ := hBudgets τ τ.property
  have hImproved := hStopped hη hηstop hτpos hpre hτtime ε μ μ₀ hε hεsum
    (hflow.restrict hτpos.le τ.property.2) (fun i => (htransport i).restrict τ.property.2)
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport
    (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) τ.property.2)
    (fun t ht i => hτGood t ht i)
    (fun t ht i j hij => hsep t (hscope ht) i j hij)
    V (fun t ht => hfield t (hscope ht)) hS hV hdiv (fun t ht => hTube t (hscope ht))
    (IntervalFlowRestriction.absolutelyContinuous_restrict hΩ hτpos.le τ.property.2) hsupτ hbudgetτ
  have hτeq : (τ : ℝ) = T := by
    apply le_antisymm τ.property.2
    by_contra hn
    have hτT : (τ : ℝ) < T := lt_of_not_ge hn
    have hHalf (i : ι) : ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (centers μ i τ) (R / 2) → μ i τ x = 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hh⟩ :=
        hImproved.1 (τ : ℝ) ⟨hτpos.le, le_rfl⟩ i
      exact hh
    have hStart (i : ι) (x : Plane) (hx : x ∈ Metric.closedBall (centers μ i τ) r) :
        ((τ : ℝ), x) ∈ S :=
      hTube τ τ.property i x (Metric.closedBall_subset_closedBall (by linarith only [hr]) hx)
    obtain ⟨τ', hττ', hG'⟩ := RightRestartClusterCarrier.exists_larger_goodTime
      hτT hR hRr ε hflow htransport h1 hTop hpos hmass hτGood hHalf hS hV.continuousOn hStart hfield
    have hbad : (τ' : ℝ) ≤ (τ : ℝ) := hmax hG'
    exact (not_lt_of_ge hbad) hττ'
  simpa only [hτeq] using hImproved

end EulerLean.Patch.UnstoppedLocalizedSourceConcentration
