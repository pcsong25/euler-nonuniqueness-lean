import EulerLean.Patch.MatchingStoppedSourceSupportC1
import EulerLean.Patch.SourceSupportRadiusContinuity
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Foundation.ContinuousSupportStop

/-!
# The actual C1 source support stop cannot occur

Source PDF p.80, first contact after the actual (7.9) comparison. ONE
threshold/radius/constant precedes ALL original data and histories.
Initial compact probability data and the SAME physical Osgood drift
construct the actual continuous whole-interval support radius. The
numerical initial support hypothesis makes it strictly below the stop.

On EVERY initial stopped prefix the ORIGINAL functions, phase primitive,
flow, transport, Pe, fields and nonnegative source budget restrict without
changing the physical clock. The proved C1 support improvement gives a
half-radius carrier for the SAME current densities. The true essential
carrier/radius equivalence converts that result to the WHOLE-interval
radius, without identifying separately selected prefix representatives.
Continuous first contact therefore excludes the stop, and the actual
stopped estimate applies on the whole interval.

No future support, stopping/crossing certificate, current moment, label
AC, maximum derivative, time-smooth potential, per-prefix phase or desired
rate is an input. Actual whole-time separation, qualitative physical
velocity and actual C1 exterior caps/source budget remain assumptions;
constructing simultaneous geometry/growth and the histories is separate.
Material B and V/G1 C1 remain ONLY INTERIOR also on every prefix.
-/

noncomputable section
namespace EulerLean.Patch.MatchingUnstoppedSourceSupportC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceEssentialSupport SourceSupportRadiusContinuity MaterialStreamHessian
open scoped ENNReal Topology

theorem exists_constants {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < r ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
        (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
        {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
        (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
        (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
        (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
        (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
        (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
        (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
        {spre : ℝ} (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
        (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
          Cinit * (η * (1 + spre)) ^ 8)
        (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
            (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
        (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
        {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
        (_hRange : 1 + 2*U*T ≤ Ao)
        (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
        (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x-y‖ ≤ Ao →
          ‖u t x-u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x-y‖)
        (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
        (P : ℝ × Plane → ℝ) (_hP : Continuous P)
        (_hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x)))
        (_hDP : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1, x)) p.2))
        (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hG : ∀ i, ContDiffOn ℝ 1
          (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hmatch : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
          perp (gradient (fun z => P (t, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x)
        (A B H : ℝ → ℝ) (c vframe : ℝ → Plane) {Ω : ℝ → ℝ}
        (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hWm : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ))
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
        (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
        (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
        (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2*r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ A t)
        (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centers μ j t‖ < 2*r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
              (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t,x)‖ ≤ B t)
        (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2*r →
          ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ H t)
        (_hBudgetI : Integrable (RotationCost.budget A B H
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ)) Ω)
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ)) Ω t) ≤ C0),
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R/2) → μ i t x = 0) ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre+t)) → μ i t x = 0) := by
  obtain ⟨R,hR,hRr,hR1,ηs,hηs,hηs1,hηsr,C,hC,hStopped⟩ :=
    MatchingStoppedSourceSupportC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨ηi,hηi,_,hInitialSmall⟩ := SupportScale.exists_threshold hCinit hR
  let η₀ := min ηs ηi
  refine ⟨R,hR,hRr,hR1,η₀,lt_min hηs hηi,(min_le_left _ _).trans_lt hηs1,
    (min_le_left _ _).trans_lt hηsr,C,hC,?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep P hP hPSlice hDP hV hG hmatch A B H c vframe Ω hΩ hAm hBm hHm hWm
    hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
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
        (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ)) Ω t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ha := hA0 t ht
    have hb0 := hB0 t ht
    have hh := hH0 t ht
    have hw := (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t).coe_nonneg
    dsimp only [RotationCost.budget]
    positivity
  have himprove (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T)
      (hstop : ∀ t ∈ Icc (0 : ℝ) τ,σ t ≤ R) : σ τ ≤ R/2 := by
    have hscope (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : t ∈ Icc (0 : ℝ) T := ⟨ht.1,ht.2.trans hτ.2⟩
    have hscopeOpen (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) τ) : t ∈ Ioo (0 : ℝ) T :=
      ⟨ht.1,ht.2.trans_le hτ.2⟩
    have hdom : (volume : Measure ℝ).restrict (Icc 0 τ) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl hτ.2) le_rfl
    have hsupport (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
        ∀ i,∀ᵐ x ∂(volume : Measure Plane),x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0 :=
      (hProperties.2.2.2 t (hscope t ht) R hR.le).mp (hstop t ht)
    have hbudgetτ := IntervalFlowRestriction.nonneg_budget_restrict hτ.1.le hτ.2 hBudgetI hBudgetNonneg hBudget
    have hresult := hStopped hη hηstopped hτ.1 ε μ μ₀ hε hεsum
      (hflow.restrict hτ.1.le hτ.2) (fun i => (htransport i).restrict hτ.2)
      h1 hTop hpos hheight hmass hc hinit hpre (by linarith [hτ.2]) hinit24 hinitSupport
      (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) hτ.2)
      (IntervalFlowRestriction.continuousOn_spacetime_restrict hu hτ.2)
      hU hAo hCo (by nlinarith [mul_le_mul_of_nonneg_left hτ.2 hU])
      (IntervalFlowRestriction.speed_restrict hspeed hτ.2)
      (IntervalFlowRestriction.osgood_modulus_restrict hmod hτ.2)
      hsupport (fun t ht => hsep t (hscope t ht)) P hP hPSlice hDP
      (fun i => (hV i).mono (fun p hp => ⟨hscopeOpen p.1 hp.1,hp.2⟩))
      (fun i => (hG i).mono (fun p hp => ⟨hscopeOpen p.1 hp.1,hp.2⟩))
      (fun i t ht => hmatch i t (hscope t ht)) A B H c vframe
      (IntervalFlowRestriction.absolutelyContinuous_restrict hΩ hτ.1.le hτ.2)
      (hAm.mono_measure hdom) (hBm.mono_measure hdom) (hHm.mono_measure hdom) (hWm.mono_measure hdom)
      (fun t ht => hA0 t (hscope t ht)) (fun t ht => hB0 t (hscope t ht))
      (fun t ht => hH0 t (hscope t ht)) (fun t ht => hsup t (hscope t ht))
      (fun t ht => hDA t (hscope t ht)) (fun t ht => hDB t (hscopeOpen t ht))
      (fun t ht => hDH t (hscope t ht)) hbudgetτ.1 hbudgetτ.2.2.2
    apply (hProperties.2.2.2 τ ⟨hτ.1.le,hτ.2⟩ (R/2) (half_pos hR).le).mpr
    exact fun i => (hresult τ ⟨hτ.1.le,le_rfl⟩ i).1
  have hNoContact : ∀ t ∈ Icc (0 : ℝ) T,σ t < R :=
    ContinuousSupportStop.lt_of_stopped_improvement hT.le hR hσcontinuous hσinitial himprove
  have hWholeSupport (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ i,∀ᵐ x ∂(volume : Measure Plane),x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0 :=
    (hProperties.2.2.2 t ht R hR.le).mp (hNoContact t ht).le
  exact hStopped hη hηstopped hT ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
    hinit hpre htime hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hWholeSupport hsep
    P hP hPSlice hDP hV hG hmatch A B H c vframe hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup
    hDA hDB hDH hBudgetI hBudget

end EulerLean.Patch.MatchingUnstoppedSourceSupportC1
