import EulerLean.Patch.StoppedSourceSupport
import EulerLean.Patch.SourceExteriorNormIdentification

/-!
# Stopped support improvement with the literal source exterior norms

Source: Lemma 3.2 and the support comparison on PDF pp.24 and 80. The
coefficient functions are the ACTUAL restricted L-infinity norms on the
union of ALL open 2r balls. The material coefficient maximizes over each
frozen point velocity on that ENTIRE union. There are no supplied A/B/H
functions, measurability assertions or derivative-bound oracles.

The SAME physical transport derives centroid AC and the mean-frame
defect integrability. Genuine local field regularity derives the literal
norm continuity, pointwise bounds and complete budget integrability.
Only the numerical source budget remains assumed. All constants are
unchanged from the proved stopped-support theorem and precede all data.
The provisional stopped support, positive interval and qualitative actual
continuous bounded Osgood field hypotheses remain explicit. Removal of
the original support stop is a separate theorem.
-/

noncomputable section
namespace EulerLean.Patch.LiteralNormSourceSupport

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def budget (r : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (Ω : ℝ → ℝ) : ℝ → ℝ :=
  RotationCost.budget
    (SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V)
    (SourceExteriorNormIdentification.materialNorm (2 * r) ε (centers μ) V)
    (SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V)
    (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω

theorem budget_nonneg (r : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ) (t : ℝ) : 0 ≤ budget r ε μ V Ω t := by
  obtain ⟨hA, hB, hH⟩ := SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t
  have hW := (PrescribedExteriorTransport.sourceDefect ε μ V
    (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t).coe_nonneg
  dsimp only [budget, RotationCost.budget]
  positivity

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ 1 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C > 0,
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
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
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
    (_hbudget : (∫ t in 0..T, budget r ε μ V Ω t) ≤ C0),
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0) ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) := by
  obtain ⟨R, hR, hRr, hR1, η₀, hη₀, hη01, C, hC, hSupport⟩ :=
    StoppedSourceSupport.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨R, hR, hRr, hR1, η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo
    hRange hspeed hmod hs hsep V hfield S hS hV hdiv hTube Ω hΩ hsup hbudget
  let A := SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V
  let B := SourceExteriorNormIdentification.materialNorm (2 * r) ε (centers μ) V
  let H := SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V
  have hr2 : 0 < 2 * r := mul_pos (by norm_num) hr
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hb (i : ι) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) huAE hU hspeed).2.1
  have hn := SourceExteriorNormIdentification.source_norms_measurable_and_integrable
    hr2 hT.le hell ε hb hsep hS hV hTube
  have hcont := SourceExteriorNormIdentification.source_norms_continuous
    hr2 hT.le hell ε hb hsep hS hV hTube
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, centers μ i t) ∈ S :=
    hTube t ht i _ (Metric.mem_closedBall_self hr2.le)
  have hmean := SourceMeanCenter.transported_source_data ε hT hell hflow htransport
    (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ huAE hU hspeed hsep hΩ hS hV hgraph
  have hH2 : Integrable (fun t => H t ^ 2) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (hcont.2.2.pow 2).integrableOn_compact isCompact_Icc
  have hD : Integrable (fun t => |deriv Ω t|) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    simpa only [Real.norm_eq_abs] using CompactLabelScalarMaximum.integrable_norm_deriv hT hΩ
  have hbudgeti : Integrable (budget r ε μ V Ω) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    ((((hn.1.2.add hn.2.1.2).add hn.2.2.2).add hH2).add hD).add hmean.2.2.2
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : ‖x - centers μ i t‖ < r) :=
    SourceExteriorNormIdentification.source_norms_bound hr2 ε hS hV (hTube t ht) i i
      (show x ∈ Metric.closedBall (centers μ i t) (2 * r) from
        Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx.le.trans (by linarith : r ≤ 2 * r)))
  exact hSupport hη hηη hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hs hsep
    V hfield hS hV hdiv hTube A B H hΩ hn.1.1 hn.2.1.1 hn.2.2.1
    (fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).1)
    (fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).2.1)
    (fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).2.2)
    hsup (fun t ht i x hx => (hbound t ht i x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).1)
    (fun t ht i x hx => (hbound t ht i x hx).2.1)
    (fun t ht i x hx => (hbound t ht i x hx).2.2) hbudgeti hbudget

end EulerLean.Patch.LiteralNormSourceSupport
