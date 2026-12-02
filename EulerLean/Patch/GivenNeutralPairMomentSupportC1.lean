import EulerLean.Patch.GivenNeutralPairVarianceConcentrationC1
import EulerLean.Patch.NeutralPairSourceNorms
import EulerLean.Patch.NeutralPairCrossQuotientRotationBudgetC0
import EulerLean.Patch.MatchingSourcePhysicalMomentGrowthC1
import EulerLean.Patch.MatchingStoppedSourceSupportC1

/-!
# One actual matching potential for stopped neutral-pair moment and support

PDF25,80--81. Crot is fixed BEFORE Cv, then all radii/constants and a
late eta threshold precede original histories. ONE actual matching P
from the genuine pair variance producer is retained for BOTH existing
C1 engines. Actual variance derives W/budget; neither is a premise.
The common-stop half improvement uses the final polynomial threshold.
No endpoint mean jet, potential time derivative, separation improvement,
first-stop removal, age reset or broader Euler theorem is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.GivenNeutralPairMomentSupportC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport MaterialStreamHessian
open scoped ENNReal Topology

/-- Literal SAME-potential stopped conclusions; an OUTPUT, never an input certificate. -/
def Properties (r R C η T spre:ℝ) (μ:Fin 2→ℝ→Plane→ℝ) (u:ℝ→Plane→Plane)
    (P:ℝ×Plane→ℝ) (Bspace:Set Plane):Prop:=
      Continuous P ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x))) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) ∧
      HasCompactSupport P ∧ IsCompact Bspace ∧ (∀ t x, x ∉ Bspace → P (t,x)=0) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.closedBall (centers μ i t) (3*r),
        perp (gradient (fun y => P (t,y)) x)=exterior μ u t x ∧
        fderiv ℝ (fun z => perp (gradient (fun y => P (t,y)) z)) x=fderiv ℝ (exterior μ u t) x) ∧
      IntervalClusterEnergy.EnergyLaw T (NeutralPairEnergyTransport.energy η μ P)
        (NeutralPairEnergyRateC1.radialSourceRate μ u) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (∑ i, (variance (μ i t) + deficit η (μ i t))) +
          |NeutralPairEnergyTransport.energy η μ P t| ≤ C * η ^ 2 ∧
        ∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t)) ∧
    ∀t∈Icc (0:ℝ) T,∀i,
      Integrable (fun x:Plane=>μ i t x*‖x-centers μ i t‖^24) volume ∧
      0≤(∫x:Plane,μ i t x*‖x-centers μ i t‖^24) ∧
      (∫x:Plane,μ i t x*‖x-centers μ i t‖^24)≤C*(η*(1+spre+t))^8 ∧
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t)
        (C*SupportScale.polynomialRadius η (spre+t))→μ i t x=0) ∧
      C*SupportScale.polynomialRadius η (spre+t)<R/2 ∧
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) (R/2)→μ i t x=0)

theorem exists_constants {r ell ellPlus A₀ Cinit:ℝ} (hr:0<r) (hell:0<ell)
    (hrl:r≤ell/16) (hPlus:0≤ellPlus) (hA₀:0≤A₀) (hCinit:0≤Cinit):
    ∃R>0,R<r ∧ R≤ell/32 ∧ ∃δ>0,δ≤1 ∧ ∃η₀>0,η₀<1 ∧ η₀<R ∧ ∃C≥1,
      ∀{η T spre:ℝ} (_hη:0<η) (_hηη:η<η₀) (_hT:0<T)
      (_hpre:0≤spre) (_htime:spre+T≤η^(-1/2:ℝ))
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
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
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖)
    (_hUpper:∀t∈Icc (0:ℝ) T,‖separation μ t‖≤2*ellPlus)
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
      ∃(P:ℝ×Plane→ℝ) (Bspace:Set Plane),Properties r R C η T spre μ u P Bspace :=by
  let Crot:=NeutralPairRotationBudgetC0.allowance A₀ ellPlus
  have hCrot:0≤Crot:=by
    exact add_nonneg (add_nonneg hA₀ hPlus) (by norm_num:(0:ℝ)≤2)
  obtain ⟨Rv,hRv,hRvr,hRvell,δ,hδ,hδ1,ηv,hηv,hηv1,hηvR,Cv,hCv,hGiven⟩:=
    GivenNeutralPairVarianceConcentrationC1.exists_constants hr hell hrl hA₀ hCinit
  obtain ⟨Rm,hRm,hRmr,hRmell,hRm1,Cm,hCm,hMoment⟩:=
    MatchingSourcePhysicalMomentGrowthC1.exists_constants (ι:=Fin 2) hr hell hrl hCrot hCinit hCv.le
  obtain ⟨Rs,hRs,hRsr,hRs1,ηs,hηs,hηs1,hηsr,Cs,hCs,hSupport⟩:=
    MatchingStoppedSourceSupportC1.exists_constants (ι:=Fin 2) hr hell hrl hCrot hCinit
  let R:=min (Rv/2) (min Rm Rs)
  have hR:0<R:=lt_min (half_pos hRv) (lt_min hRm hRs)
  have hRRv:R<Rv:=(min_le_left _ _).trans_lt (half_lt_self hRv)
  have hRRm:R≤Rm:=(min_le_right _ _).trans (min_le_left _ _)
  have hRRs:R≤Rs:=(min_le_right _ _).trans (min_le_right _ _)
  have hRr:R<r:=hRRv.trans hRvr
  let C:=1+Cv+Cm+Cs
  have hC1:1≤C:=by
    calc 1≤1+Cv:=le_add_of_nonneg_right hCv.le
         _≤1+Cv+Cm:=le_add_of_nonneg_right hCm.le
         _≤C:=le_add_of_nonneg_right hCs.le
  have hCvC:Cv≤C:=by
    calc Cv≤1+Cv:=le_add_of_nonneg_left zero_le_one
         _≤1+Cv+Cm:=le_add_of_nonneg_right hCm.le
         _≤C:=le_add_of_nonneg_right hCs.le
  have hCmC:Cm≤C:=
    (le_add_of_nonneg_left (add_nonneg zero_le_one hCv.le)).trans (le_add_of_nonneg_right hCs.le)
  have hCsC:Cs≤C:=le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one hCv.le) hCm.le)
  obtain ⟨ηl,hηl,hLate⟩:=NeutralPairRotationBudgetC0.exists_late_threshold ell Cv
  obtain ⟨ηp,hηp,hηp1,hHalf⟩:=SupportScale.exists_threshold (zero_le_one.trans hC1) (half_pos hR)
  let η₀:=min ηv (min ηs (min ηl (min ηp (R/2))))
  have hη₀:0<η₀:=lt_min hηv (lt_min hηs (lt_min hηl (lt_min hηp (half_pos hR))))
  have hη0v:η₀≤ηv:=min_le_left _ _
  have hη0s:η₀≤ηs:=(min_le_right _ _).trans (min_le_left _ _)
  have hη0l:η₀≤ηl:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη0p:η₀≤ηp:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη0R:η₀<R:=((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt (half_lt_self hR)
  refine ⟨R,hR,hRr,hRRm.trans hRmell,δ,hδ,hδ1,η₀,hη₀,hη0v.trans_lt hηv1,hη0R,C,hC1,?_⟩
  intro η T spre hη hηη hT hpre htime μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod hs hsep hUpper
    hVC hSlice hGC hDiv hV hG A B H hAm hBm hA0 hB0 hH0 hsup hDA hDB hDH hHm hcross hbudgeti hbudget
  have huAE:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane)) (measurableSet_Icc.prod MeasurableSet.univ)
  have hsV (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) Rv→μ i t x=0:=by
    filter_upwards [hs t ht i] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_ball hRRv hin))
  obtain ⟨P,Bspace,hP,hPSlice,hDP,hHP,hComp,hBspace,hPspace,hMatch,hEnergy,hVariance⟩:=
    hGiven hη (hηη.trans_le hη0v) hT μ μ₀ hflow htransport h1 hTop hpos hheight hmass hc hinit hμ huAE
      hU hspeed hsV hsep hVC hSlice hGC hDiv hV hG A B H hAm hBm hA0 hB0 hH0 hsup hDA hDB
      (fun t ht=>hcross t (Ioo_subset_Icc_self ht)) hbudgeti hbudget
  have hVar (t:ℝ) (ht:t∈Icc (0:ℝ) T):(∑i,variance (μ i t))≤Cv*η^2:=by
    have hh:(∑i,variance (μ i t))≤∑i,(variance (μ i t)+deficit η (μ i t)):=
      Finset.sum_le_sum (fun i _=>le_add_of_nonneg_right ((hVariance t ht).2 i).2)
    exact hh.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hVariance t ht).1)
  have hsOpen (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) r→μ i t x=0:=by
    filter_upwards [hs t ht i] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_ball hRr hin))
  have hTwoFour:2*r≤4*r:=mul_le_mul_of_nonneg_right (by norm_num:(2:ℝ)≤4) hr.le
  have hC2 (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2) (x:Plane) (hx:x∈Metric.ball (centroid (μ i) t) (2*r)):
      ContDiffAt ℝ 2 (exterior μ u t) x:=
    ((hSlice i t ht).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hTwoFour hx))).of_le (WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤⊤))
  have hrEight:r≤ell/8:=hrl.trans (div_le_div_of_nonneg_left hell.le (by norm_num:(0:ℝ)<8) (by norm_num:(8:ℝ)≤16))
  have hLocalTime:T≤η^(-1/2:ℝ):=(le_add_of_nonneg_left hpre).trans htime
  have hRot:=NeutralPairCrossQuotientRotationBudgetC0.rotation_budget hT hr hell hrEight
    hflow htransport h1 hTop hpos hmass hc hμ huAE hu hU hspeed hsep hsOpen A H hA0 hC2
    (fun t ht i x hx=>hDH t ht i x (by simpa only [Metric.mem_ball,dist_eq_norm] using hx)) hcross
    hCv.le hUpper (fun t ht=>by simpa only [Fin.sum_univ_two] using hVar t ht) hPlus hδ1 B hAm hBm hHm hB0 hsup hbudgeti hbudget hη hLocalTime
    (hLate η hη (hηη.le.trans hη0l))
  let c:=SourceMeanCenter.center μ
  let a:=deriv c
  let Ω:=fun _:ℝ=>(0:ℝ)
  have hΩ:AbsolutelyContinuousOnInterval Ω 0 T:=contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hCenterMatch (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      perp (gradient (fun x=>P (t,x)) (centers μ i t))=exterior μ u t (centers μ i t):=
    (hMatch i t ht _ (Metric.mem_closedBall_self (mul_nonneg (by norm_num:(0:ℝ)≤3) hr.le))).1
  have hWm:=PrescribedExteriorTransport.aestronglyMeasurable_defectBound strengths μ P (exterior μ u) c a Ω
    hCenterMatch hRot.2.1.aestronglyMeasurable
  have hBudgetI:Integrable (RotationCost.budget A B H
      (fun t=>(RigidEnergyRateEstimate.defectBound strengths μ P c a Ω t:ℝ)) Ω)
      ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (PrescribedExteriorTransport.integrable_budget_iff_source strengths μ P (exterior μ u) c a Ω A B H hCenterMatch).mpr hRot.2.2.2.1
  have hBudget:(∫t in 0..T,RotationCost.budget A B H
      (fun t=>(RigidEnergyRateEstimate.defectBound strengths μ P c a Ω t:ℝ)) Ω t)≤Crot:=by
    rw [PrescribedExteriorTransport.integral_budget_eq_source strengths μ P (exterior μ u) c a Ω A B H hT.le hCenterMatch]
    exact (le_add_of_nonneg_left hA₀).trans hRot.2.2.2.2.2.1
  have hSepAll:=NeutralPairSourceNorms.pair_separation (b:=centers μ) (ell:=ell) (T:=T) hsep
  have hPpoint (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      PointEnergyVelocity.pointVelocity strengths (centers μ) P t i=pointVelocity μ u t i:=by
    rw [PrescribedExteriorTransport.pointVelocity_eq_source strengths (centers μ) P (exterior μ u) t (hCenterMatch t ht)]
    rw [NeutralPairSourceNorms.sourcePointVelocity_eq]
    rfl
  have hDBP (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i j:Fin 2) (x:Plane) (hx:‖x-centers μ j t‖<2*r):
      ‖materialJacobian (Function.uncurry (exterior μ u))
        (PointEnergyVelocity.pointVelocity strengths (centers μ) P t i) (t,x)‖≤B t:=by
    rw [hPpoint t (Ioo_subset_Icc_self ht) i]
    exact hDB t ht i j x hx
  have hεabs (i:Fin 2):|strengths i|=1:=by fin_cases i <;> norm_num [strengths]
  have hεsq (i:Fin 2):strengths i^2=1:=by fin_cases i <;> norm_num [strengths]
  have hεsum:(∑i:Fin 2,strengths i)=0:=by simp [Fin.sum_univ_two,strengths]
  have hsM (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) Rm→μ i t x=0:=by
    filter_upwards [hs t ht i] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_closedBall hRRm hin))
  have hsS (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) Rs→μ i t x=0:=by
    filter_upwards [hs t ht i] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_closedBall hRRs hin))
  have hThreeFour:3*r≤4*r:=mul_le_mul_of_nonneg_right (by norm_num:(3:ℝ)≤4) hr.le
  have hMatchOpen (i:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (x:Plane) (hx:x∈Metric.ball (centers μ i t) (3*r)):
      perp (gradient (fun y=>P (t,y)) x)=exterior μ u t x:=
    (hMatch i t ht x (Metric.ball_subset_closedBall hx)).1
  have hMom:=hMoment hT strengths μ μ₀ hflow htransport h1 hTop hpos hmass hc hμ huAE hU hspeed
    P c a Ω hΩ hεabs hη ((hηη.trans_le hη0v).le.trans hηv1.le) hpre htime hinit24 hsM hSepAll hVar
    A B H hA0 hB0 hH0 (fun t ht=>(hsup t ht).trans (by
      calc A₀≤A₀+ellPlus:=le_add_of_nonneg_right hPlus
           _≤Crot:=le_add_of_nonneg_right (by norm_num:(0:ℝ)≤2)))
    (fun _ _=>by simpa only [Ω,abs_zero] using hCrot) hP hPSlice hDP hV hG
    (fun i t ht=>(hSlice i t ht).mono (Metric.ball_subset_ball hThreeFour))
    (fun i t ht x hx=>hDiv i t ht x (Metric.ball_subset_ball hThreeFour hx)) hMatchOpen hDA hDBP hDH
    hAm hBm hHm hWm hBudgetI hBudget
  have hSupp:=hSupport hη (hηη.trans_le hη0s) hT strengths μ μ₀ hεsq hεsum
    hflow htransport h1 hTop hpos hheight hmass hc hinit hpre htime hinit24 hinitSupport hμ hu
    hU hAo hCo hRange hspeed hmod hsS (fun t ht i j hij=>hSepAll t ht i j hij.symm)
    P hP hPSlice hDP hV hG hMatchOpen A B H c a hΩ hAm hBm hHm hWm hA0 hB0 hH0
    hRot.2.2.2.2.1 hDA (fun t ht i j x hx=>by
      rw [NeutralPairSourceNorms.sourcePointVelocity_eq]
      exact hDB t ht i j x hx) hDH hBudgetI hBudget
  refine ⟨P,Bspace,hP,hPSlice,hDP,hHP,hComp,hBspace,hPspace,hMatch,hEnergy,?_,?_⟩
  · intro t ht
    exact ⟨(hVariance t ht).1.trans (mul_le_mul_of_nonneg_right hCvC (sq_nonneg η)),(hVariance t ht).2⟩
  · intro t ht i
    have hPoly0:0≤SupportScale.polynomialRadius η (spre+t):=by
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (add_nonneg zero_le_one (add_nonneg hpre ht.1)) _)
    have hSmall:=hHalf η hη (hηη.trans_le hη0p) (spre+t) (add_nonneg hpre ht.1)
      ((add_le_add (le_refl spre) ht.2).trans htime)
    have hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t)
        (C*SupportScale.polynomialRadius η (spre+t))→μ i t x=0:=by
      filter_upwards [(hSupp t ht i).2] with x hx
      exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hCsC hPoly0) hin))
    refine ⟨(hMom i t ht).1,(hMom i t ht).2.1,(hMom i t ht).2.2.trans
      (mul_le_mul_of_nonneg_right hCmC (by positivity)),hCarrier,hSmall,?_⟩
    filter_upwards [hCarrier] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_closedBall hSmall.le hin))

end EulerLean.Patch.GivenNeutralPairMomentSupportC1
