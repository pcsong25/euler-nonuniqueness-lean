import EulerLean.Patch.EssentialInitialGivenNeutralPairMomentSupportC1
import EulerLean.Patch.NeutralPairSeparation
import EulerLean.Patch.NeutralPairStopGeometry

/-!
# Same-potential stopped C1 moment/support and separation

PDF25,80--81. ONE genuine essential-initial moment/support producer
retains its SAME P and literal Properties constant C. Actual variance
then supplies the original centroid cancellation/FTC engine; the
separation coefficient is explicitly 2+C. Its small threshold follows
C and eta0, before all original data. No joint time infinity, incoming
variance/W/rate, endpoint jet or first-stop removal is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EssentialInitialGivenNeutralPairMomentSupportSeparationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport MaterialStreamHessian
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
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ellMinus/2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖≤2*ellPlus)
    (_hinitSep:ellMinus≤‖separation μ 0‖ ∧ ‖separation μ 0‖≤ellPlus)
    (_hVC : ∀ i, ContinuousOn (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hSlice : ∀ i t, t ∈ Icc (0 : ℝ) T →
      ContDiffOn ℝ (⊤ : ℕ∞) (exterior μ u t) (Metric.ball (centers μ i t) (4*r)))
    (_hGC : ∀ i, ContinuousOn
      (fun p : ℝ × Plane => fderiv ℝ (exterior μ u p.1) p.2)
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hDiv : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (4*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (exterior μ u t) x).toLinearMap = 0)
    (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (_hG : ∀ i, ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (A B H : ℝ → ℝ)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t)
    (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (exterior μ u t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B t)
    (_hDH:∀t∈Icc (0:ℝ) T,∀i x,‖x-centroid (μ i) t‖<2*r→
      ‖fderiv ℝ (fderiv ℝ (exterior μ u t)) x‖≤H t)
    (_hHm:AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 T)))
    (_hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (_hbudgeti : Integrable (NeutralPairVarianceConcentration.budget A B H) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ),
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
        ellMinus/2<‖separation μ t‖ ∧ ‖separation μ t‖<2*ellPlus  :=by
  have hPlus:0<ellPlus:=hMinus.trans_le hOrder
  have hrlHalf:r≤(ellMinus/2)/16:=by
    calc r≤ellMinus/32:=hrl
         _=(ellMinus/2)/16:=by ring
  obtain ⟨R,hR,hRr,hRl,δm,hδm,hδm1,η₀,hη₀,hη01,hη0R,C,hC,hGiven⟩:=
    EssentialInitialGivenNeutralPairMomentSupportC1.exists_constants hr (half_pos hMinus)
      hrlHalf hPlus.le hA₀ hCinit
  have hR32:R≤ellMinus/32:=by
    calc R≤(ellMinus/2)/32:=hRl
         _=ellMinus/64:=by ring
         _≤ellMinus/32:=div_le_div_of_nonneg_left hMinus.le (by norm_num) (by norm_num)
  have hC0:0≤C:=zero_le_one.trans hC
  have hCs:0<2+C:=add_pos_of_pos_of_nonneg (by norm_num) hC0
  have hden:0<(2+C)*(ellPlus+η₀^2):=
    mul_pos hCs (add_pos_of_pos_of_nonneg hPlus (sq_nonneg η₀))
  let δs:=(ellMinus/4)/((2+C)*(ellPlus+η₀^2))
  let δ₀:=min δm δs
  have hδs:0<δs:=div_pos (by positivity) hden
  have hδ₀:0<δ₀:=lt_min hδm hδs
  have hQuarter:(2+C)*(ellPlus+η₀^2)*δ₀≤ellMinus/4:=by
    calc _≤(2+C)*(ellPlus+η₀^2)*δs:=mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
         _=ellMinus/4:=mul_div_cancel₀ _ hden.ne'
  refine ⟨R,hR,hRr,hR32,δ₀,hδ₀,(min_le_left _ _).trans hδm1,
    η₀,hη₀,hη01,hη0R,C,hC,hQuarter,?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass
    hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod hs hsep hinitSep
    hVC hSlice hGC hDiv hV hG A B H hAm hBm hA0 hB0 hH0 hsup hDA hDB hDH hHm hcross hbudgeti hbudget
  obtain ⟨P,Bspace,hProps⟩:=hGiven hη hηη hT hpre htime μ μ₀ hflow htransport h1 hTop hpos hheight hmass
    hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hs
    (fun t ht=>(hsep t ht).1) (fun t ht=>(hsep t ht).2)
    hVC hSlice hGC hDiv hV hG A B H hAm hBm hA0 hB0 hH0 hsup hDA hDB hDH hHm hcross hbudgeti
    (hbudget.trans (hδδ.trans (min_le_left _ _)))
  have hRetain:=hProps
  obtain ⟨_,_,_,_,_,_,_,_,_,hVariance,hMoment⟩:=hProps
  have hvar (t:ℝ) (ht:t∈Icc (0:ℝ) T):variance (μ 0 t)+variance (μ 1 t)≤C*η^2:=by
    have hh:(∑i,variance (μ i t))≤∑i,(variance (μ i t)+deficit η (μ i t)):=
      Finset.sum_le_sum (fun i _=>le_add_of_nonneg_right ((hVariance t ht).2 i).2)
    have hb:=hh.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hVariance t ht).1)
    simpa only [Fin.sum_univ_two] using hb
  have hcost:=NeutralPairSeparation.cost_from_budget hT.le hAm hHm hA0 hB0 hH0 hbudgeti hbudget
  have huAE:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane)) (measurableSet_Icc.prod MeasurableSet.univ)
  classical
  let K (i:Fin 2):Set Plane:=Metric.closedBall (∫y:Plane,μ₀ i y • y) (Cinit*SupportScale.polynomialRadius η spre)
  let ν₀ (i:Fin 2):Plane→ℝ:=SourceInitialRearrangement.compactRepresentative (K i) (μ₀ i)
  have hEq (i:Fin 2):ν₀ i=ᵐ[volume]μ₀ i:=
    SourceInitialRearrangement.compactRepresentative_ae_eq (hinitSupport i)
  have hCompact (i:Fin 2):HasCompactSupport (ν₀ i):=
    SourceInitialRearrangement.hasCompactSupport_compactRepresentative (isCompact_closedBall _ _) (μ₀ i)
  have hν1 (i:Fin 2):MemLp (ν₀ i) 1 volume:=(memLp_congr_ae (hEq i)).mpr (h1 i)
  have hνTop (i:Fin 2):MemLp (ν₀ i) ⊤ volume:=(memLp_congr_ae (hEq i)).mpr (hTop i)
  have hνpos (i:Fin 2):∀ᵐx∂(volume:Measure Plane),0≤ν₀ i x:=by
    filter_upwards [hEq i,hpos i] with x he hp
    rwa [he]
  have hνmass (i:Fin 2):(∫x:Plane,ν₀ i x)=1:=(integral_congr_ae (hEq i)).trans (hmass i)
  have hνtransport (i:Fin 2):Flow.ExactTransportOn T (μ i) (ν₀ i) X:=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (hEq i).symm).mp (htransport i)
  have hsOpen (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) R→μ i t x=0:=by
    filter_upwards [(hMoment t ht i).2.2.2.2.2] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_ball (half_lt_self hR) hin))
  have hfield (t:ℝ) (_ht:t∈Icc (0:ℝ) T) (x:Plane):
      u t x=canonicalVelocity (fun y=>μ 0 t y-μ 1 t y) x+exterior μ u t x:=by
    dsimp only [exterior,ClusterVarianceDynamics.exteriorField,ClusterVarianceDynamics.clusterVorticity]
    rw [vorticity_eq]
    simpa only [add_comm] using (sub_add_cancel (u t x) (canonicalVelocity (fun y=>μ 0 t y-μ 1 t y) x)).symm
  have hTwoR:2*R≤2*r:=mul_le_mul_of_nonneg_left hRr.le (by norm_num)
  have hFour:2*R≤4*r:=hTwoR.trans (mul_le_mul_of_nonneg_right (by norm_num:(2:ℝ)≤4) hr.le)
  have hC2 (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2) (x:Plane) (hx:‖x-centroid (μ i) t‖<2*R):
      ContDiffAt ℝ 2 (exterior μ u t) x:=by
    have hxB:x∈Metric.ball (centers μ i t) (4*r):=by
      rw [Metric.mem_ball,dist_eq_norm]
      exact hx.trans_le hFour
    exact ((hSlice i t ht).contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).of_le
      (WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤⊤))
  have hR16:R≤ellMinus/16:=hR32.trans
    (div_le_div_of_nonneg_left hMinus.le (by norm_num) (by norm_num))
  have hd:=NeutralPairSeparation.displacement_of_variance hT hR hMinus hPlus.le hR16 hC0
    hflow hνtransport hν1 hνTop hνpos hνmass hCompact hμ huAE hU hspeed hfield hsOpen hsep hvar
    A H hA0 hH0 hcost.1 ((hcost.2 T ⟨hT.le,le_rfl⟩).2) hC2
    (fun t ht i x hx=>hDH t ht i x (hx.trans_le hTwoR)) hcross
  refine ⟨P,Bspace,hRetain,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,?_⟩
  intro t ht
  have hcoef:2*ellPlus+C*η^2≤(2+C)*(ellPlus+η^2):=by
    calc _≤(2*ellPlus+C*η^2)+(C*ellPlus+2*η^2):=
           le_add_of_nonneg_right (add_nonneg (mul_nonneg hC0 hPlus.le) (mul_nonneg (by norm_num) (sq_nonneg η)))
         _=(2+C)*(ellPlus+η^2):=by ring
  have hGap:‖separation μ t-separation μ 0‖≤(2+C)*(ellPlus+η^2)*δ:=
    (hd.2.2.2.2 t ht).2.trans (mul_le_mul_of_nonneg_right hcoef hδ.le)
  have hSmall:(2+C)*(ellPlus+η^2)*δ≤ellMinus/4:=by
    calc _≤(2+C)*(ellPlus+η₀^2)*δ:=mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hη.le hηη.le 2)) hCs.le) hδ.le
         _≤(2+C)*(ellPlus+η₀^2)*δ₀:=mul_le_mul_of_nonneg_left hδδ hden.le
         _≤ellMinus/4:=hQuarter
  have hHalf:=NeutralPairStopGeometry.le_half_of_quarter_gap hMinus hOrder hinitSep (hGap.trans hSmall)
  have hStrict:ellMinus/2<‖separation μ t‖ ∧ ‖separation μ t‖<2*ellPlus:=
    (NeutralPairStopGeometry.lt_one_iff hMinus hPlus _).mp (hHalf.trans_lt (by norm_num))
  exact ⟨(hd.2.2.2.2 t ht).1,hGap,hSmall,hHalf,hStrict⟩

end EulerLean.Patch.EssentialInitialGivenNeutralPairMomentSupportSeparationC1
