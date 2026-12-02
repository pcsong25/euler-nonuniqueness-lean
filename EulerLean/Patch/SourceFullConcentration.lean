import EulerLean.Patch.SourceMeanPhysicalMomentGrowth
import EulerLean.Patch.SourceGivenExteriorSupportRate
import EulerLean.Patch.UnstoppedSourceSupport

/-!
# Full concentration from actual source transport and coefficient bounds

Source: Lemma 3.2 and Section 7.1, PDF pp.24 and 75--80.
The given-field variance assembly below constructs its genuine local
scalar stream and retains the actual arithmetic-mean frame. Future
support is explicit only in this intermediate assembly. The final
concentration theorem removes it through the proved original-time
support comparison. Qualitative continuous bounded Osgood flow inputs
remain explicit; this file does not construct arbitrary-time Euler flows.
-/

noncomputable section
namespace EulerLean.Patch.SourceFullConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The provided exterior field produces the true stream and all local
regularity needed by the original-time energy estimate. No scalar stream,
defect measurability, current patch properties or variance bound is input. -/
theorem given_variance {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧
      ∀ {η T R : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (_hR : 0 < R) (_hRr : R < r / 2)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (A B H : ℝ → ℝ) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T))) (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) r →
      ‖fderiv ℝ (V t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.materialJacobian
        (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i) (t, x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.spatialHessian
        (Function.uncurry V) (t, x)‖ ≤ H t)
    (_hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
        ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0),
      ∀ t ∈ Icc (0 : ℝ) T,
        (∑ i, (variance (μ i t) + deficit η (μ i t))) ≤
          VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
        (∑ i, variance (μ i t)) ≤
          VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
        ∀ i, 0 ≤ deficit η (μ i t) := by
  obtain ⟨η₀, hη₀, hη01, _, hVariance⟩ :=
    SourceVarianceConcentration.exists_core_threshold (ι := ι) (half_pos hr) hell
      (by linarith : r / 2 ≤ ell / 16) hC0 hCinit
  refine ⟨η₀, hη₀, hη01, ?_⟩
  intro η T R hη hηη hT hR hRr ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hμ hu U hU hspeed hs hsep
    V hfield S hS hV hdiv hTube A B H Ω hΩ hA hB hH
    hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  let b := centers μ
  let c := SourceMeanCenter.center μ
  let vframe := deriv c
  let ue := PrescribedExteriorTransport.velocity ε μ V
  have hflowe := PrescribedExteriorTransport.regularLagrangianFlow_velocity hfield hflow
  have hue := PrescribedExteriorTransport.aestronglyMeasurable_velocity hfield hu
  have hspeede := PrescribedExteriorTransport.speed_velocity hfield hspeed
  have hext : ClusterVarianceDynamics.exteriorField ε μ ue = V :=
    PrescribedExteriorTransport.exteriorField_velocity ε μ V
  have hb (i : ι) : AbsolutelyContinuousOnInterval (b i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1
  have hTube' : ClusterSupportTube.tube b T (2 * r) ⊆ S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hm := (ClusterSupportTube.mem_componentTube_iff b i T (2 * r) p).mp hi
    exact hTube p.1 hm.1 i p.2 hm.2
  obtain ⟨P, G, hP, hG, hGS, hTubeG, hstream⟩ :=
    ClusterLocalStream.exists_cluster_stream hT.le hr hell hrl hb
      (fun t ht i j hij => hsep t ht i j hij.symm) hS hV hdiv hTube'
  have hbox (t : Icc (0 : ℝ) T) (i : ι) : ∃ J : Set ℝ, IsOpen J ∧ (t : ℝ) ∈ J ∧
      J ×ˢ Metric.closedBall (b i t) r ⊆ G := by
    apply ClusterLocalStream.exists_time_neighborhood hG (isCompact_closedBall _ _)
    rintro ⟨s, x⟩ ⟨hs', hx⟩
    have he : s = t := mem_singleton_iff.mp hs'
    subst s
    exact hTubeG (ClusterSupportTube.mem_tube b i t.property hx)
  choose J hJ htJ hJG using hbox
  let J' := fun t : ℝ => if ht : t ∈ Icc (0 : ℝ) T then J ⟨t, ht⟩ else fun _ : ι => Set.univ
  have hJopen (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : IsOpen (J' t i) := by
    simpa only [J', dif_pos ht] using hJ ⟨t, ht⟩ i
  have htJ' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : t ∈ J' t i := by
    simpa only [J', dif_pos ht] using htJ ⟨t, ht⟩ i
  have hprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      J' t i ×ˢ Metric.ball (b i t) (2 * (r / 2)) ⊆ G := by
    rintro ⟨s, x⟩ ⟨hs', hx⟩
    apply hJG ⟨t, ht⟩ i
    refine ⟨by simpa only [J', dif_pos ht] using hs', ?_⟩
    exact Metric.ball_subset_closedBall (by simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx)
  have hcenter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      perp (gradient (fun x => P (t, x)) (b i t)) = V t (b i t) :=
    hstream _ (hTubeG (ClusterSupportTube.centers_mem_tube b hr.le ht i))
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      PointEnergyVelocity.pointVelocity ε b P t = PrescribedExteriorTransport.sourcePointVelocity ε b V t :=
    PrescribedExteriorTransport.pointVelocity_eq_source ε b P V t (hcenter t ht)
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, b i t) ∈ S :=
    hTube t ht i _ (Metric.mem_closedBall_self (by linarith))
  have hmean := SourceMeanCenter.transported_source_data ε hT hell hflow htransport
    (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hu hU hspeed hsep hΩ hS hV hgraph
  have hW' := PrescribedExteriorTransport.aestronglyMeasurable_defectBound ε μ P V c vframe Ω
    hcenter hmean.2.2.2.aestronglyMeasurable
  have hbudgeti' := (PrescribedExteriorTransport.integrable_budget_iff_source ε μ P V c vframe Ω A B H hcenter).mpr hbudgeti
  have hbudget' : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ)) Ω t) ≤ C0 := by
    rw [PrescribedExteriorTransport.integral_budget_eq_source ε μ P V c vframe Ω A B H hT.le hcenter]
    exact hbudget
  have hvar := hVariance hη hηη hT hR hRr ε μ μ₀ hε hεsum hflowe htransport
    h1 hTop hpos hheight hmass hc hinit hμ hue hU hspeede hs hsep P J' hJopen htJ'
    (by intro t ht i; rw [hext]; exact hV.mono ((hprod t ht i).trans hGS))
    (by
      intro t ht i s hs' x hx
      rw [hext]
      exact hdiv (s, x) (hGS (hprod t ht i ⟨hs', hx⟩)))
    (by
      intro t ht i s hs' x hx
      exact (hP.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))).contDiffAt)
    (by
      intro t ht i s hs' x hx
      rw [hext]
      exact hstream (s, x) (hprod t ht i ⟨hs', hx⟩))
    A B H c vframe hΩ hA hB hH hW' hA0 hB0
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht) hsup
    (by
      intro t ht i x hx
      rw [hext]
      apply hDA t ht i x
      simpa only [Metric.mem_ball, dist_eq_norm, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx)
    (by
      intro t ht i x hx
      rw [hext, hpoint t ht]
      exact hDB t ht i x (by linarith)) hbudgeti' hbudget'
  intro t ht
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hvar t ht).1,
    (hvar t ht).2.1, (hvar t ht).2.2⟩

/-- One choice of constants precedes every physical interval and datum.
All three concentration estimates and the actual AE centroid defect follow
from the same original transport and prescribed exterior field. In particular,
no future support, variance, moment, rate or scalar-stream bound is supplied. -/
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
          C * η ^ 2 * (1 + H t)) := by
  obtain ⟨Rs, hRs, hRsr, hRs1, ηs, hηs, hηs1, Cs, hCs, hSupport⟩ :=
    UnstoppedSourceSupport.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨Rm, hRm, hRmr, hRm1, ηm, hηm, hηm1, Cm, hCm, hMoment⟩ :=
    SourceMeanPhysicalMomentGrowth.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨ηv, hηv, hηv1, hVariance⟩ := given_variance (ι := ι) hr hell hrl hC0 hCinit
  let Cv := VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit
  have hCv : 0 ≤ Cv := VarianceConcentration.boundConstant_nonneg (Nat.cast_nonneg _) hell hC0 hCinit
  let J := 256 * (Fintype.card ι : ℝ) / ell ^ 3
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let C := 1 + Cs + Cm + Cv + (J + 1) * Cv
  have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith only [hCs, hCm, hCv, hJ]
  have hCCs : Cs ≤ C := by dsimp only [C]; nlinarith only [hCs, hCm, hCv, hJ]
  have hCCm : Cm ≤ C := by dsimp only [C]; nlinarith only [hCs, hCm, hCv, hJ]
  have hCCv : Cv ≤ C := by dsimp only [C]; nlinarith only [hCs, hCm, hCv, hJ]
  have hCJ : J * Cv ≤ C := by dsimp only [C]; nlinarith only [hCs, hCm, hCv, hJ]
  let Ra := min Rm (r / 4)
  have hRa : 0 < Ra := lt_min hRm (by positivity)
  have hRar : Ra < r / 2 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ηa, hηa, _, hSmall⟩ := SupportScale.exists_threshold hCs.le hRa
  obtain ⟨ηp, hηp, hPowerSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const hr)
  let η₀ := min ηs (min ηm (min ηv (min ηa (ηp / 2))))
  have hη₀ : 0 < η₀ := lt_min hηs (lt_min hηm (lt_min hηv (lt_min hηa (half_pos hηp))))
  refine ⟨η₀, hη₀, (min_le_left _ _).trans_lt hηs1, C, hC1, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep V hfield S hS hV hdiv hTube A B H Ω hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hηs' : η < ηs := hηη.trans_le (min_le_left _ _)
  have hηm' : η < ηm := hηη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηv' : η < ηv := hηη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηa' : η < ηa := hηη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hηp' : η < ηp := (hηη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))).trans (half_lt_self hηp)
  have hη1 : η ≤ 1 := hηs'.le.trans hηs1.le
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsupport := hSupport hη hηs' hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod
    hsep V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Ra → μ i t x = 0 := by
    have hh := hSmall η hη hηa' (spre + t) (by linarith [ht.1]) (by linarith [ht.2])
    filter_upwards [(hsupport t ht i).2] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hh.le hin))
  have hsMoment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Rm → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall (min_le_left _ _) hin))
  have hmom := hMoment hη hηm' hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ huAE hU hspeed hsMoment hsep
    V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hvar := hVariance hη hηv' hT hRa hRar ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hμ huAE hU hspeed hs hsep
    V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hI0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : 0 ≤ variance (μ i t) :=
    integral_nonneg_of_ae ((hp t ht i).2.2.1.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : variance (μ i t) ≤ Cv * η ^ 2 :=
    (Finset.single_le_sum (fun j _ => hI0 t ht j) (Finset.mem_univ i)).trans (hvar t ht).2.1
  constructor
  · intro t ht i
    have hID : variance (μ i t) + deficit η (μ i t) ≤ Cv * η ^ 2 :=
      (Finset.single_le_sum (fun j _ => add_nonneg (hI0 t ht j) ((hvar t ht).2.2 j))
        (Finset.mem_univ i)).trans (hvar t ht).1
    have hpoly : 0 ≤ SupportScale.polynomialRadius η (spre + t) := by
      unfold SupportScale.polynomialRadius
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith [ht.1]) _)
    refine ⟨hI0 t ht i, (hvar t ht).2.2 i,
      hID.trans (mul_le_mul_of_nonneg_right hCCv (sq_nonneg η)), (hmom i t ht).1,
      (hmom i t ht).2.1, (hmom i t ht).2.2.trans
        (mul_le_mul_of_nonneg_right hCCm (by positivity)), ?_, ?_, hPowerSmall ⟨hη, hηp'⟩⟩
    · filter_upwards [(hsupport t ht i).2] with x hx
      exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hCCs hpoly) hin))
    · exact (mul_le_mul_of_nonneg_left
        (SupportScale.polynomialRadius_le hη hη1 (by linarith [ht.1]) (by linarith [ht.2]))
        (zero_le_one.trans hC1)).trans_eq (by ring)
  · have hcent (i : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) huAE hU hspeed
    have hεabs (i : ι) : |ε i| = 1 := by
      rcases sq_eq_one_iff.mp (hε i) with hi | hi <;> simp only [hi, abs_one, abs_neg]
    have hsBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
        ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ i t) (r / 2) → μ i t x = 0 := by
      filter_upwards [hs t ht i] with x hx
      exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hin).trans_lt hRar)))
    filter_upwards [ae_all_iff.mpr (fun i => (hcent i).2.2.1),
      huAE.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hdt hut htm
    have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
    intro i
    refine ⟨hdt i, ?_⟩
    have hsrc := CentroidDynamics.sourceRate_eq_centroidRate ε μ u V
      (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.2)
      hut (hspeed t ht) (hfield t ht) i
    have hInternal := CentroidAveragingError.internal_centroid_error ε (fun j => μ j t) i hεabs
      (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.1)
      (fun j => (hp t ht j).2.2.2) (half_pos hr) hell (by linarith) (hsBall t ht) (hsep t ht i)
    have hV2 (x : Plane) (hx : ‖x - centers μ i t‖ < 2 * (r / 2)) : ContDiffAt ℝ 2 (V t) x := by
      have hpS : (t, x) ∈ S := hTube t ht i x
        (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using (show ‖x - centers μ i t‖ ≤ 2 * r by linarith)))
      exact ((hV.contDiffAt (hS.mem_nhds hpS)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hExterior := CentroidAveragingError.exterior_centroid_error (half_pos hr)
      (hp t ht i).2.1 (hp t ht i).2.2.1 (hp t ht i).2.2.2 (hsBall t ht i) hV2
      (fun x hx => hDH t ht i x (by
        change ‖x - centers μ i t‖ < 2 * (r / 2) at hx
        linarith only [hx]))
    have hInternalEq : (∫ x : Plane, μ i t x • CentroidAveragingError.internalField ε (fun j => μ j t) i x) -
        CentroidAveragingError.pointField ε (fun j => μ j t) i = CentroidDynamics.internalError ε μ i t := by
      rw [hInternal.2.1]
      simp only [CentroidDynamics.internalError, ClusterImpulse.internalError, CentroidAveragingError.pointField,
        smul_sub, Finset.sum_sub_distrib]
    have hδint : ‖CentroidDynamics.internalError ε μ i t‖ ≤ J * (∑ j, variance (μ j t)) := by
      rw [← hInternalEq]
      exact hInternal.2.2.2
    have hδext : ‖CentroidDynamics.exteriorError (μ i) V t‖ ≤ H t * variance (μ i t) := hExterior.2
    have heq : deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i =
        CentroidDynamics.internalError ε μ i t + CentroidDynamics.exteriorError (μ i) V t := by
      change deriv (centroid (μ i)) t - _ = _
      rw [(hdt i).deriv, ← hsrc.2.2.2]
      change CentroidDynamics.pointVelocity ε μ V i t + CentroidDynamics.internalError ε μ i t +
        CentroidDynamics.exteriorError (μ i) V t - CentroidDynamics.pointVelocity ε μ V i t = _
      abel
    rw [heq]
    calc
      _ ≤ J * (∑ j, variance (μ j t)) + H t * variance (μ i t) :=
        (norm_add_le _ _).trans (add_le_add hδint hδext)
      _ ≤ J * (Cv * η ^ 2) + H t * (Cv * η ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hvar t ht).2.1 hJ)
          (mul_le_mul_of_nonneg_left (hIi t ht i) (hH0 t ht))
      _ ≤ C * η ^ 2 * (1 + H t) := by
        have h1 := mul_le_mul_of_nonneg_right hCJ (sq_nonneg η)
        have h2 := mul_le_mul_of_nonneg_right hCCv (mul_nonneg (sq_nonneg η) (hH0 t ht))
        nlinarith only [h1, h2]

end EulerLean.Patch.SourceFullConcentration
