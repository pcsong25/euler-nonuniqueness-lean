import EulerLean.Patch.SourceFullConcentration
import EulerLean.Patch.LiteralNormUnstoppedSupport

/-!
# Full positive-interval concentration with literal source exterior norms

Source: the numerical conclusions of Lemma 3.2, PDF page 24. The actual
open UNION2r L-infinity norms define A/H and the all-frozen-direction B.
Their regularity, nonnegativity, pointwise bounds and source budget L1
are proved from actual transport and the original local smooth field.
Only numerical source bounds remain; no coefficient functions or
regularity certificates are supplied as assumptions.

The SAME constants precede all data and the SAME physical flow gives
variance/deficit control, physical moment24 integrability and growth,
whole-interval polynomial support and the actual AE centroid defect.
No future carrier, variance/moment/rate bound, scalar stream, angle or
centroid jet is assumed. Positive T, initial density certificates and the
qualitative continuous bounded Osgood field remain explicit. Zero T and
the complete literal rearrangement/bounded-flow source contract are
separate bridges; this is not full named Lemma 3.2 certification.
-/

noncomputable section
namespace EulerLean.Patch.LiteralNormFullConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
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
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
    (_hRange : 1 + 2 * U * T ≤ Ao)
    (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
      ‖u t x - u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x - y‖)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T,
      SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t + |Ω t| ≤ C0)
    (_hbudget : (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0),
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
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V t)) := by
  obtain ⟨η₀, hη₀, hη01, C, hC, hFull⟩ :=
    SourceFullConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo
    hRange hspeed hmod hsep V hfield S hS hV hdiv hTube Ω hΩ hsup hbudget
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  obtain ⟨hA, hB, hH, hA0, hB0, hH0, hDA, hDB, hDH, hBudgetI⟩ :=
    LiteralNormUnstoppedSupport.coefficient_certificates hr hT hell ε hflow htransport
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ huAE hU hspeed hsep hS hV hTube hΩ
  exact hFull hη hηη hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hsep
    V hfield hS hV hdiv hTube
    (SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V)
    (SourceExteriorNormIdentification.materialNorm (2 * r) ε (centers μ) V)
    (SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V)
    hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hbudget

end EulerLean.Patch.LiteralNormFullConcentration
