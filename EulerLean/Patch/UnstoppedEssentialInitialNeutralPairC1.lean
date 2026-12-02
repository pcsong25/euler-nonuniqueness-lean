import EulerLean.Patch.EssentialInitialGivenNeutralPairMomentSupportSeparationC1
import EulerLean.Patch.SourceSupportRadiusContinuity
import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Foundation.StrictCoupledSupportStop

/-!
# Simultaneous C1 neutral support and separation continuation

PDF25,80--81. Original bounded continuous Osgood transport constructs
whole-horizon centroid continuity and the true essential-label radius
before any stopped confinement is used. The proved coupled first-contact
argument invokes the SAME C1 producer on its strict past/weak endpoint.
All analytic data and genuine budget integrability are prefix-local;
the callback contains no potential or desired concentration law.
Each call retains one P. Final P belongs to the final whole-prefix call.
This conditional source consumer does not discharge hierarchy geometry.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UnstoppedEssentialInitialNeutralPairC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport MaterialStreamHessian
open SourceEssentialSupport SourceSupportRadiusContinuity
open GivenNeutralPairMomentSupportC1 (Properties)
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit:ℝ} (hr:0<r) (hMinus:0<ellMinus)
    (hOrder:ellMinus≤ellPlus) (hrl:r≤ellMinus/32) (hA₀:0≤A₀) (hCinit:0≤Cinit):
    ∃R>0,R<r ∧ R≤ellMinus/32 ∧ ∃δ₀>0,δ₀≤1 ∧ ∃η₀>0,η₀<1 ∧ η₀<R ∧ ∃C≥1,
      (2+C)*(ellPlus+η₀^2)*δ₀≤ellMinus/4 ∧
      ∀{η δ T spre:ℝ} (_hη:0<η) (_hηη:η<η₀) (_hδ:0<δ) (_hδδ:δ≤δ₀) (_hT:0<T)
      (_hpre:0≤spre) (_htime:spre+T≤η^(-1/2:ℝ))
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24:∀i,(∫x:Plane,μ₀ i x*‖x-(∫y:Plane,μ₀ i y • y)‖^24)≤Cinit*(η*(1+spre))^8)
    (_hinitSupport:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (∫y:Plane,μ₀ i y • y) (Cinit*SupportScale.polynomialRadius η spre)→μ₀ i x=0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0:ℝ) T×ˢuniv))
    {U Ao Co:ℝ} (_hU:0≤U) (_hAo:0<Ao) (_hCo:0≤Co) (_hRange:1+2*U*T≤Ao)
    (_hspeed:∀t∈Icc (0:ℝ) T,∀x:Plane,‖u t x‖≤U)
    (_hmod:∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤Ao→‖u t x-u t y‖≤Co*Osgood.osgoodModulus Ao ‖x-y‖)
    (_hinitSep:ellMinus≤‖separation μ 0‖ ∧ ‖separation μ 0‖≤ellPlus)
    (A B H : ℝ → ℝ)
    (_hcheck : ∀ τ ∈ Ioc (0:ℝ) T,
      (∀ t ∈ Icc (0:ℝ) τ, ∀ i, ∀ᵐ x ∂(volume:Measure Plane),
        x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x=0) →
      (∀ t ∈ Icc (0:ℝ) τ, ellMinus/2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2*ellPlus) →
      (∀ t ∈ Ico (0:ℝ) τ, ellMinus/2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2*ellPlus) →
      (∀ i, ContinuousOn (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) τ ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)}) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) τ →
      ContDiffOn ℝ (⊤ : ℕ∞) (exterior μ u t) (Metric.ball (centers μ i t) (4*r))) ∧
      (∀ i, ContinuousOn
      (fun p : ℝ × Plane => fderiv ℝ (exterior μ u p.1) p.2)
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) τ ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)}) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) τ → ∀ x ∈ Metric.ball (centers μ i t) (4*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (exterior μ u t) x).toLinearMap = 0) ∧
      (∀ i, ContDiffOn ℝ 1 (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) τ ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)}) ∧
      (∀ i, ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) τ ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)}) ∧
      (AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 τ))) ∧
      (AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 τ))) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ A t) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ B t) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, 0 ≤ H t) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, A t ≤ A₀) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (exterior μ u t) x‖ ≤ A t) ∧
      (∀ t ∈ Ioo (0 : ℝ) τ, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B t) ∧
      (∀t∈Icc (0:ℝ) τ,∀i x,‖x-centroid (μ i) t‖<2*r→
      ‖fderiv ℝ (fderiv ℝ (exterior μ u t)) x‖≤H t) ∧
      (AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 τ))) ∧
      (∀ t ∈ Icc (0 : ℝ) τ,
      ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖) ∧
      (Integrable (NeutralPairVarianceConcentration.budget A B H) ((volume : Measure ℝ).restrict (Icc 0 τ))) ∧
      ((∫ t in 0..τ, NeutralPairVarianceConcentration.budget A B H t) ≤ δ)),
      ∃(P:ℝ×Plane→ℝ) (Bspace:Set Plane),Properties r R C η T spre μ u P Bspace ∧
      (∀i,AbsolutelyContinuousOnInterval (centroid (μ i)) 0 T) ∧
      AbsolutelyContinuousOnInterval (separation μ) 0 T ∧
      Integrable (differenceRate μ (exterior μ u)) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
        (∀i,HasDerivAt (centroid (μ i)) (pairRate μ (exterior μ u) i t) t) ∧
          HasDerivAt (separation μ) (differenceRate μ (exterior μ u) t) t) ∧
      ∀t∈Icc (0:ℝ) T,
        separation μ t-separation μ 0=∫s in 0..t,differenceRate μ (exterior μ u) s ∧
        ‖separation μ t-separation μ 0‖≤(2+C)*(ellPlus+η^2)*δ ∧
        (2+C)*(ellPlus+η^2)*δ≤ellMinus/4 ∧
        NeutralPairStopGeometry.monitor ellMinus ellPlus (separation μ t)≤1/2 ∧
        ellMinus/2<‖separation μ t‖ ∧ ‖separation μ t‖<2*ellPlus := by
  obtain ⟨R,hR,hRr,hRl,δ₀,hδ₀,hδ01,ηs,hηs,hηs1,hηsR,C,hC,hQuarter,hStopped⟩ :=
    EssentialInitialGivenNeutralPairMomentSupportSeparationC1.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  obtain ⟨ηi,hηi,_,hInitialSmall⟩ := SupportScale.exists_threshold hCinit hR
  let η₀ := min ηs ηi
  have hη₀ : 0<η₀ := lt_min hηs hηi
  have hQuarter' : (2+C)*(ellPlus+η₀^2)*δ₀≤ellMinus/4 := by
    have hsq : η₀^2≤ηs^2 := pow_le_pow_left₀ hη₀.le (min_le_left _ _) 2
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (by linarith only [hC])) hδ₀.le).trans hQuarter
  refine ⟨R,hR,hRr,hRl,δ₀,hδ₀,hδ01,η₀,hη₀,
    (min_le_left _ _).trans_lt hηs1,(min_le_left _ _).trans_lt hηsR,C,hC,hQuarter',?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass
    hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod hinitSep A B H hcheck
  classical
  have hηstop : η<ηs := hηη.trans_le (min_le_left _ _)
  have hηinitial : η<ηi := hηη.trans_le (min_le_right _ _)
  have hPlus : 0<ellPlus := hMinus.trans_le hOrder
  let K (i:Fin 2) : Set Plane := Metric.closedBall (∫y:Plane,μ₀ i y • y)
    (Cinit*SupportScale.polynomialRadius η spre)
  let ν₀ (i:Fin 2) : Plane→ℝ := SourceInitialRearrangement.compactRepresentative (K i) (μ₀ i)
  have hEq (i:Fin 2) : ν₀ i=ᵐ[volume]μ₀ i :=
    SourceInitialRearrangement.compactRepresentative_ae_eq (hinitSupport i)
  have hc (i:Fin 2) : HasCompactSupport (ν₀ i) :=
    SourceInitialRearrangement.hasCompactSupport_compactRepresentative (isCompact_closedBall _ _) (μ₀ i)
  have hν1 (i:Fin 2) : MemLp (ν₀ i) 1 volume := (memLp_congr_ae (hEq i)).mpr (h1 i)
  have hνpos (i:Fin 2) : ∀ᵐx∂(volume:Measure Plane),0≤ν₀ i x := by
    filter_upwards [hEq i,hpos i] with x he hp
    rwa [he]
  have hνmass (i:Fin 2) : (∫x:Plane,ν₀ i x)=1 := (integral_congr_ae (hEq i)).trans (hmass i)
  have hνtransport (i:Fin 2) : Flow.ExactTransportOn T (μ i) (ν₀ i) X :=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (hEq i).symm).mp (htransport i)
  have hνCenter (i:Fin 2) : (∫y:Plane,ν₀ i y • y)=(∫y:Plane,μ₀ i y • y) :=
    integral_congr_ae ((hEq i).mono fun _ hx=>by simp only [hx])
  have hνSupport (i:Fin 2) : ∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (∫y:Plane,μ₀ i y • y) (Cinit*SupportScale.polynomialRadius η spre)→ν₀ i x=0 := by
    filter_upwards [hEq i,hinitSupport i] with x he hs
    exact fun hn=>he.trans (hs hn)
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)) := by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  let Z := IntervalContinuousFlow.forward T u
  let W := IntervalContinuousFlow.inverse T u
  have hZcont := IntervalContinuousFlow.continuous_forward_inverse hT hU hAo hCo hRange hu hspeed hmod
  have hflowZ : Flow.IsInvertibleRegularLagrangianFlowOn T u Z W :=
    IntervalContinuousFlow.regularLagrangianFlow hT hU hAo hCo hRange hu hspeed hmod hflow
  have htransportZ (i:Fin 2) : Flow.ExactTransportOn T (μ i) (ν₀ i) Z :=
    IntervalContinuousFlow.exactTransport_forward hT hU hAo hCo hRange hu hspeed hmod hflow (hνtransport i)
  have hZjoint : ContinuousOn (Function.uncurry Z) (Icc (0:ℝ) T×ˢuniv) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hZcont.1.comp (show Continuous (fun p:Icc (0:ℝ) T×ˢ(univ:Set Plane)=>
      ((⟨p.1.1,p.2.1⟩:Icc (0:ℝ) T),p.1.2)) by fun_prop)
  have hb (i:Fin 2) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (hνtransport i)
      (memLp_one_iff_integrable.mp (hν1 i)) (hc i) (hμ i) huAE hU hspeed).2.1
  have hProperties := source_properties hT.le hflowZ htransportZ hν1 hνpos hνmass hc hZjoint (centers μ) hb
  let σ := rawRadius ν₀ Z (centers μ)
  let g (t:ℝ) := NeutralPairStopGeometry.monitor ellMinus ellPlus (separation μ t)
  have hσContinuous : ContinuousOn σ (Icc (0:ℝ) T) := hProperties.1
  have hgContinuous : ContinuousOn g (Icc (0:ℝ) T) :=
    NeutralPairStopGeometry.continuousOn_of_ac hT.le hb ellMinus ellPlus
  have hgInitial : g 0<1 :=
    (NeutralPairStopGeometry.nonpos_of_initial hMinus hPlus hinitSep).trans_lt zero_lt_one
  have hσInitial : σ 0<R := by
    have hpoly : 0≤SupportScale.polynomialRadius η spre := by
      unfold SupportScale.polynomialRadius
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith only [hpre]) _)
    have hne (i:Fin 2) : (essentialSupport (ν₀ i)).Nonempty :=
      nonempty_essentialSupport (hν1 i) (hνpos i) (hνmass i)
    have hbound : σ 0≤Cinit*SupportScale.polynomialRadius η spre := by
      apply rawRadius_le_of_all_labels (mul_nonneg hCinit hpoly) hne
      intro i x hx
      have hK := support_subset_closed (hν1 i).aestronglyMeasurable Metric.isClosed_closedBall (hνSupport i)
      have hZ0 : Z 0 x=x := IntervalContinuousFlow.forward_zero hT hU hAo hCo hRange hu hspeed hmod x
      have hc0 : centers μ i 0=∫y:Plane,ν₀ i y • y :=
        IntervalCentroidTransport.centroid_initial hT.le hflow (hνtransport i)
      rw [hZ0,hc0,hνCenter i]
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hK hx
    exact hbound.trans_lt (hInitialSmall η hη hηinitial spre hpre (by linarith only [htime,hT.le]))
  have hApply (τ:ℝ) (hτ:τ∈Ioc (0:ℝ) T)
      (hs:∀t∈Icc (0:ℝ) τ,∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid (μ i) t) R→μ i t x=0)
      (hsep:∀t∈Icc (0:ℝ) τ,ellMinus/2≤‖separation μ t‖ ∧ ‖separation μ t‖≤2*ellPlus)
      (hpast:∀t∈Ico (0:ℝ) τ,ellMinus/2<‖separation μ t‖ ∧ ‖separation μ t‖<2*ellPlus) := by
    obtain ⟨hVC,hSlice,hGC,hDiv,hV,hG,hAm,hBm,hA0,hB0,hH0,hsup,hDA,hDB,hDH,hHm,hcross,hbudgeti,hbudget⟩ :=
      hcheck τ hτ hs hsep hpast
    exact hStopped hη hηstop hδ hδδ hτ.1 hpre (by linarith only [htime,hτ.2]) μ μ₀
      (hflow.restrict hτ.1.le hτ.2) (fun i=>(htransport i).restrict hτ.2)
      h1 hTop hpos hheight hmass hinit hinit24 hinitSupport
      (fun i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) hτ.2)
      (IntervalFlowRestriction.continuousOn_spacetime_restrict hu hτ.2)
      hU hAo hCo (by nlinarith only [hRange,mul_le_mul_of_nonneg_left hτ.2 hU])
      (IntervalFlowRestriction.speed_restrict hspeed hτ.2)
      (IntervalFlowRestriction.osgood_modulus_restrict hmod hτ.2)
      hs hsep hinitSep hVC hSlice hGC hDiv hV hG A B H hAm hBm hA0 hB0 hH0 hsup hDA hDB hDH hHm
      hcross hbudgeti hbudget
  have himprove (τ:ℝ) (hτ:τ∈Ioc (0:ℝ) T)
      (hpast:∀t∈Ico (0:ℝ) τ,σ t<R ∧ g t<1)
      (hend:σ τ≤R ∧ g τ≤1) : σ τ≤R/2 ∧ g τ≤(1:ℝ)/2 := by
    have hscope (t:ℝ) (ht:t∈Icc (0:ℝ) τ) : t∈Icc (0:ℝ) T := ⟨ht.1,ht.2.trans hτ.2⟩
    have hclosed (t:ℝ) (ht:t∈Icc (0:ℝ) τ) : σ t≤R ∧ g t≤1 := by
      rcases lt_or_eq_of_le ht.2 with hlt|heq
      · exact ⟨(hpast t ⟨ht.1,hlt⟩).1.le,(hpast t ⟨ht.1,hlt⟩).2.le⟩
      · simpa only [heq] using hend
    have hsupport (t:ℝ) (ht:t∈Icc (0:ℝ) τ) :
        ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) R→μ i t x=0 :=
      (hProperties.2.2.2 t (hscope t ht) R hR.le).mp (hclosed t ht).1
    have hsep (t:ℝ) (ht:t∈Icc (0:ℝ) τ) : ellMinus/2≤‖separation μ t‖ ∧ ‖separation μ t‖≤2*ellPlus :=
      (NeutralPairStopGeometry.le_one_iff hMinus hPlus _).mp (hclosed t ht).2
    have hpastSep (t:ℝ) (ht:t∈Ico (0:ℝ) τ) : ellMinus/2<‖separation μ t‖ ∧ ‖separation μ t‖<2*ellPlus :=
      (NeutralPairStopGeometry.lt_one_iff hMinus hPlus _).mp (hpast t ht).2
    obtain ⟨P,Bspace,hProps,hAC,hSepAC,hDiffI,hJets,hGap⟩ := hApply τ hτ hsupport hsep hpastSep
    constructor
    · apply (hProperties.2.2.2 τ ⟨hτ.1.le,hτ.2⟩ (R/2) (half_pos hR).le).mpr
      intro i
      exact (hProps.2.2.2.2.2.2.2.2.2.2 τ ⟨hτ.1.le,le_rfl⟩ i).2.2.2.2.2
    · exact (hGap τ ⟨hτ.1.le,le_rfl⟩).2.2.2.1
  have hNoContact : ∀t∈Icc (0:ℝ) T,σ t<R ∧ g t<1 :=
    CoupledSupportStop.lt_of_strict_past_improvement hT.le hR zero_lt_one
      hσContinuous hgContinuous hσInitial hgInitial himprove
  have hWholeSupport (t:ℝ) (ht:t∈Icc (0:ℝ) T) :
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) R→μ i t x=0 :=
    (hProperties.2.2.2 t ht R hR.le).mp (hNoContact t ht).1.le
  have hWholeSep (t:ℝ) (ht:t∈Icc (0:ℝ) T) : ellMinus/2≤‖separation μ t‖ ∧ ‖separation μ t‖≤2*ellPlus :=
    (NeutralPairStopGeometry.le_one_iff hMinus hPlus _).mp (hNoContact t ht).2.le
  exact hApply T ⟨hT,le_rfl⟩ hWholeSupport hWholeSep
    (fun t ht=>(NeutralPairStopGeometry.lt_one_iff hMinus hPlus _).mp (hNoContact t ⟨ht.1,ht.2.le⟩).2)

end EulerLean.Patch.UnstoppedEssentialInitialNeutralPairC1
