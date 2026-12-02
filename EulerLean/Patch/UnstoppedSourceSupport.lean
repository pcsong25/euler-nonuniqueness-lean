import EulerLean.Patch.StoppedSourceSupport
import EulerLean.Patch.SourceSupportRadiusContinuity
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Foundation.ContinuousSupportStop

/-!
# Actual source support bounds with the provisional stop removed

Source: the first-contact argument after (7.9), PDF page 80. One uniform
initial threshold makes the actual raw support radius strictly smaller
than the fixed stop. Its continuity is derived from the genuine compact
essential labels and the actual continuous Osgood representative.

On every initial interval stopped at that radius, ORIGINAL-time flow,
transport, coefficients and the nonnegative source budget restrict with
all global functions unchanged. The proved PDE support improvement on
that interval gives a strict half-radius improvement for the WHOLE-time
raw radius, using the exact essential-carrier characterization. The
actual first-contact theorem then removes the stop. No identification of
two differently normalized selected maps is needed.

Initial source bounds, separation, the actual exterior bounds/budget and
qualitative continuous bounded Osgood physical velocity remain inputs.
No future support, concentration, moment/rate, all-label geometry or
crossing conclusion is assumed. This is not an arbitrary-time Euler
existence assertion or the full named Lemma3.2 certification.
-/

noncomputable section
namespace EulerLean.Patch.UnstoppedSourceSupport

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceEssentialSupport SourceSupportRadiusContinuity
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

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
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (A B H : ℝ → ℝ) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) r →
      ‖fderiv ℝ (V t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i) (t, x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.spatialHessian (Function.uncurry V) (t, x)‖ ≤ H t)
    (_hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0),
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0) ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) := by
  obtain ⟨R, hR, hRr, hR1, ηs, hηs, hηs1, C, hC, hStopped⟩ :=
    StoppedSourceSupport.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨ηi, hηi, _, hInitialSmall⟩ := SupportScale.exists_threshold hCinit hR
  let η₀ := min ηs ηi
  refine ⟨R, hR, hRr, hR1, η₀, lt_min hηs hηi,
    (min_le_left _ _).trans_lt hηs1, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep V hfield S hS hV hdiv hTube A B H Ω hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hηstopped : η < ηs := hηη.trans_le (min_le_left _ _)
  have hηinitial : η < ηi := hηη.trans_le (min_le_right _ _)
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  let Z := IntervalContinuousFlow.forward T u
  let W := IntervalContinuousFlow.inverse T u
  have hZcont := IntervalContinuousFlow.continuous_forward_inverse hT hU hAo hCo hRange hu hspeed hmod
  have hflowZ : Flow.IsInvertibleRegularLagrangianFlowOn T u Z W :=
    IntervalContinuousFlow.regularLagrangianFlow hT hU hAo hCo hRange hu hspeed hmod hflow
  have htransportZ (i : ι) : Flow.ExactTransportOn T (μ i) (μ₀ i) Z :=
    IntervalContinuousFlow.exactTransport_forward hT hU hAo hCo hRange hu hspeed hmod hflow (htransport i)
  have hZjoint : ContinuousOn (Function.uncurry Z) (Icc (0 : ℝ) T ×ˢ univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hZcont.1.comp (show Continuous (fun p : Icc (0 : ℝ) T ×ˢ (univ : Set Plane) =>
      ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) T), p.1.2)) by fun_prop)
  have hb (i : ι) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) huAE hU hspeed).2.1
  have hProperties := source_properties hT.le hflowZ htransportZ h1 hpos hmass hc hZjoint (centers μ) hb
  let σ := rawRadius μ₀ Z (centers μ)
  have hσcontinuous : ContinuousOn σ (Icc (0 : ℝ) T) := hProperties.1
  have hσinitial : σ 0 < R := by
    have hpoly : 0 ≤ SupportScale.polynomialRadius η spre := by
      unfold SupportScale.polynomialRadius
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith) _)
    have hne (i : ι) : (essentialSupport (μ₀ i)).Nonempty :=
      nonempty_essentialSupport (h1 i) (hpos i) (hmass i)
    have hbound : σ 0 ≤ Cinit * SupportScale.polynomialRadius η spre := by
      apply rawRadius_le_of_all_labels (mul_nonneg hCinit hpoly) hne
      intro i x hx
      have hK := support_subset_closed (h1 i).aestronglyMeasurable Metric.isClosed_closedBall (hinitSupport i)
      have hZ0 : Z 0 x = x := IntervalContinuousFlow.forward_zero hT hU hAo hCo hRange hu hspeed hmod x
      have hc0 : centers μ i 0 = ∫ y : Plane, μ₀ i y • y :=
        IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
      rw [hZ0, hc0]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hK hx
    exact hbound.trans_lt (hInitialSmall η hη hηinitial spre hpre (by linarith))
  have hBudgetNonneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      0 ≤ RotationCost.budget A B H
        (fun s => (PrescribedExteriorTransport.sourceDefect ε μ V
          (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω s : ℝ)) Ω t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ha := hA0 t ht
    have hb0 := hB0 t ht
    have hh := hH0 t ht
    have hw := (PrescribedExteriorTransport.sourceDefect ε μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t).coe_nonneg
    dsimp only [RotationCost.budget]
    positivity
  have himprove (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T)
      (hstop : ∀ t ∈ Icc (0 : ℝ) τ, σ t ≤ R) : σ τ ≤ R / 2 := by
    have hscope (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hτ.2⟩
    have hdom : (volume : Measure ℝ).restrict (Icc 0 τ) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl hτ.2) le_rfl
    have hsupport (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
        ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0 :=
      (hProperties.2.2.2 t (hscope t ht) R hR.le).mp (hstop t ht)
    have hbudgetτ := IntervalFlowRestriction.nonneg_budget_restrict hτ.1.le hτ.2 hbudgeti hBudgetNonneg hbudget
    have hresult := hStopped hη hηstopped hτ.1 hpre (by linarith [hτ.2]) ε μ μ₀ hε hεsum
      (hflow.restrict hτ.1.le hτ.2) (fun i => (htransport i).restrict hτ.2)
      h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport
      (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) hτ.2)
      (IntervalFlowRestriction.continuousOn_spacetime_restrict hu hτ.2)
      hU hAo hCo (by nlinarith [mul_le_mul_of_nonneg_left hτ.2 hU])
      (IntervalFlowRestriction.speed_restrict hspeed hτ.2)
      (IntervalFlowRestriction.osgood_modulus_restrict hmod hτ.2)
      hsupport (fun t ht => hsep t (hscope t ht)) V (fun t ht => hfield t (hscope t ht)) hS hV hdiv
      (fun t ht => hTube t (hscope t ht)) A B H
      (IntervalFlowRestriction.absolutelyContinuous_restrict hΩ hτ.1.le hτ.2)
      (hA.mono_measure hdom) (hB.mono_measure hdom) (hH.mono_measure hdom)
      (fun t ht => hA0 t (hscope t ht)) (fun t ht => hB0 t (hscope t ht))
      (fun t ht => hH0 t (hscope t ht)) (fun t ht => hsup t (hscope t ht))
      (fun t ht => hDA t (hscope t ht)) (fun t ht => hDB t (hscope t ht))
      (fun t ht => hDH t (hscope t ht)) hbudgetτ.1 hbudgetτ.2.2.2
    apply (hProperties.2.2.2 τ ⟨hτ.1.le, hτ.2⟩ (R / 2) (half_pos hR).le).mpr
    exact fun i => (hresult τ ⟨hτ.1.le, le_rfl⟩ i).1
  have hNoContact : ∀ t ∈ Icc (0 : ℝ) T, σ t < R :=
    ContinuousSupportStop.lt_of_stopped_improvement hT.le hR hσcontinuous hσinitial himprove
  have hWholeSupport (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0 :=
    (hProperties.2.2.2 t ht R hR.le).mp (hNoContact t ht).le
  exact hStopped hη hηstopped hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod
    hWholeSupport hsep V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget

end EulerLean.Patch.UnstoppedSourceSupport
