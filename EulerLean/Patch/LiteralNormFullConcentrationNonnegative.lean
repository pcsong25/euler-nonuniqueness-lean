import EulerLean.Patch.SourceFullConcentrationNonnegative
import EulerLean.Patch.LiteralNormUnstoppedSupport

/-!
# Literal-norm concentration on every nonnegative physical interval

Source: Lemma 3.2, PDF page 24, including T=0. The exact open UNION2r
norms and source budget are retained. Positive intervals use the actual
derived coefficient certificates. At zero length the time-slab measure
is genuinely zero, giving coefficient AE measurability and budget L1;
actual local field calculus still supplies EVERY pointwise derivative
bound at the endpoint. No endpoint centroid or rotation jet is assumed.

The full numerical concentration package, including its genuine zero-time
initial-density and moment argument, is supplied by the proved nonnegative
interval theorem. Uniform constants precede ALL data. No future support,
free coefficient, regularity, derivative-bound or budget-L1 input remains.
Initial density certificates, numerical source bounds and qualitative
bounded continuous Osgood flow inputs remain explicit. The exact combined
supremum-plus-integral source contract is a separate packaging step.
-/

noncomputable section
namespace EulerLean.Patch.LiteralNormFullConcentrationNonnegative

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem coefficient_certificates {r T ell : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, Integrable (μ₀ i) volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) :
    let A := SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V
    let B := SourceExteriorNormIdentification.materialNorm (2 * r) ε (centers μ) V
    let H := SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V
    AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) ∧ (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) r → ‖fderiv ℝ (V t) x‖ ≤ A t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i) (t, x)‖ ≤ B t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.spatialHessian (Function.uncurry V) (t, x)‖ ≤ H t) ∧
    Integrable (LiteralNormSourceSupport.budget r ε μ V Ω) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  by_cases hTp : 0 < T
  · exact LiteralNormUnstoppedSupport.coefficient_certificates hr hTp hell ε hflow htransport
      h1 hc hμ hu hU hspeed hsep hS hV hTube hΩ
  · have hTzero : T = 0 := le_antisymm (le_of_not_gt hTp) hT
    subst T
    have htime : (volume : Measure ℝ).restrict (Icc (0 : ℝ) 0) = 0 := by simp
    have hmeas (f : ℝ → ℝ) : AEStronglyMeasurable f
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 0)) := by
      rw [htime]
      exact aestronglyMeasurable_zero_measure f
    have hi : Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 0)) := by
      rw [htime]
      exact integrable_zero_measure
    have hr2 : 0 < 2 * r := mul_pos (by norm_num) hr
    have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 0) (i : ι) (x : Plane)
        (hx : ‖x - centers μ i t‖ < r) :=
      SourceExteriorNormIdentification.source_norms_bound hr2 ε hS hV (hTube t ht) i i
        (show x ∈ Metric.closedBall (centers μ i t) (2 * r) from
          Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx.le.trans (by linarith : r ≤ 2 * r)))
    exact ⟨hmeas _, hmeas _, hmeas _,
      (fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).1),
      (fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).2.1),
      (fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).2.2),
      (fun t ht i x hx => (hbound t ht i x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).1),
      (fun t ht i x hx => (hbound t ht i x hx).2.1),
      (fun t ht i x hx => (hbound t ht i x hx).2.2), hi⟩

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 ≤ T)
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
    SourceFullConcentrationNonnegative.exists_constants (ι := ι) hr hell hrl hC0 hCinit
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
    coefficient_certificates hr hT hell ε hflow htransport
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ huAE hU hspeed hsep hS hV hTube hΩ
  exact hFull hη hηη hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hsep
    V hfield hS hV hdiv hTube
    (SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V)
    (SourceExteriorNormIdentification.materialNorm (2 * r) ε (centers μ) V)
    (SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V)
    hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hbudget


end EulerLean.Patch.LiteralNormFullConcentrationNonnegative
