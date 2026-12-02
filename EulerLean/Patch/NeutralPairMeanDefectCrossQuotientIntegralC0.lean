import EulerLean.Patch.NeutralPairMeanDefectCrossQuotientC0
import EulerLean.Patch.IntegratedAdaptedTimeCost

/-!
# Actual neutral-pair mean-defect integral from the source cross quotient

Source PDF25,80--81. SAME original transport and exact arithmetic mean
first derive literal defect L1 and its true AE bound. Per-ball spatial
C2/Hessian guards and the essential cross-center quotient replace a
whole connecting-region gradient bound. Genuine majorant L1 precedes
integral comparison. The shared error remains Cv*eta^2*T and hence
Cv*eta^(3/2) under the honest time-height guard. No incoming mean jet,
W law, temporal infinity, age reset or concentration is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairMeanDefectCrossQuotientIntegralC0
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem integrated_bound {T r ell:ℝ} (hT:0<T) (hr:0<r) (hell:0<ell) (hrEll:r≤ell/8)
    {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ} {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1) (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hu:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (huC:ContinuousOn (Function.uncurry u) (Icc (0:ℝ) T×ˢuniv))
    {U:ℝ} (hU:0≤U) (hSpeed:∀t∈Icc (0:ℝ) T,∀x,‖u t x‖≤U)
    (hsep:∀t∈Icc (0:ℝ) T,ell≤‖separation μ t‖)
    (hcore:∀t∈Icc (0:ℝ) T,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centroid (μ i) t) r→μ i t x=0)
    (A H:ℝ→ℝ)
    (hA0:∀t∈Icc (0:ℝ) T,0≤A t)
    (hC2:∀t∈Icc (0:ℝ) T,∀i,∀x∈Metric.ball (centroid (μ i) t) (2*r),
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField strengths μ u t) x)
    (hH:∀t∈Icc (0:ℝ) T,∀i,∀x∈Metric.ball (centroid (μ i) t) (2*r),
      ‖fderiv ℝ (fderiv ℝ (ClusterVarianceDynamics.exteriorField strengths μ u t)) x‖≤H t)
    (hCross:∀t∈Icc (0:ℝ) T,
      ‖ClusterVarianceDynamics.exteriorField strengths μ u t (centroid (μ 0) t)-
        ClusterVarianceDynamics.exteriorField strengths μ u t (centroid (μ 1) t)‖≤A t*‖separation μ t‖)
    {ellPlus Cv η:ℝ} (hCv:0≤Cv)
    (hUpper:∀t∈Icc (0:ℝ) T,‖separation μ t‖≤2*ellPlus)
    (hVar:∀t∈Icc (0:ℝ) T,
      CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t)≤Cv*η^2)
    (hAi:Integrable A ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hHi:Integrable H ((volume:Measure ℝ).restrict (Icc 0 T))) :
    let V:=ClusterVarianceDynamics.exteriorField strengths μ u
    let c:=SourceMeanCenter.center μ
    let W:=fun t=>(PrescribedExteriorTransport.sourceDefect strengths μ V c (deriv c) (fun _=>0) t:ℝ)
    Integrable W ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∫t in 0..T,W t)≤ellPlus*(∫t in 0..T,A t)+
      Cv*η^2*((128/ell^3)*T+(∫t in 0..T,H t)/2) ∧
    ∀(_:0<η),T≤η^(-1/2:ℝ)→
      (∫t in 0..T,W t)≤ellPlus*(∫t in 0..T,A t)+
        Cv*((128/ell^3)*η^(3/2:ℝ)+η^2*(∫t in 0..T,H t)/2) := by
  dsimp only
  let V:=ClusterVarianceDynamics.exteriorField strengths μ u
  let c:=SourceMeanCenter.center μ
  let W:=fun t=>(PrescribedExteriorTransport.sourceDefect strengths μ V c (deriv c) (fun _=>0) t:ℝ)
  let K:ℝ:=128/ell^3
  let M:=fun t=>ellPlus*A t+Cv*η^2*(K+H t/2)
  have hSource:=NeutralPairMeanDefectCrossQuotientC0.source_data hT hr hell hrEll hflow htr h1 hTop hpos hmass hc hμ hu huC
    hU hSpeed hsep hcore A H hA0 hC2 hH hCross
  have hWI:Integrable W ((volume:Measure ℝ).restrict (Icc 0 T)):=hSource.2.2.2.2.2.1
  have hH0 (t:ℝ) (ht:t∈Icc (0:ℝ) T):0≤H t:=
    (ContinuousLinearMap.opNorm_nonneg _).trans
      (hH t ht 0 _ (Metric.mem_ball_self (mul_pos (by norm_num) hr)))
  have hK:0≤K:=by dsimp only [K];positivity
  have hWB:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),W t≤M t:=by
    have hh:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),W t≤M t:=by
      filter_upwards [hSource.2.2.2.2.2.2.2,ae_restrict_mem measurableSet_Ioo] with t hwt ht
      have htC:=Ioo_subset_Icc_self ht
      have ha:=mul_le_mul_of_nonneg_left (hUpper t htC) (div_nonneg (hA0 t htC) (by norm_num:(0:ℝ)≤2))
      have hv:=mul_le_mul_of_nonneg_left (hVar t htC)
        (add_nonneg hK (div_nonneg (hH0 t htC) (by norm_num:(0:ℝ)≤2)))
      change W t≤ellPlus*A t+Cv*η^2*(K+H t/2)
      dsimp only [K] at hv
      nlinarith only [hwt,ha,hv]
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hInner:Integrable (fun t=>K+H t/2) ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (integrable_const K).add (hHi.div_const 2)
  have hMi:Integrable M ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (hAi.const_mul ellPlus).add (hInner.const_mul (Cv*η^2))
  have hMiEq:(∫t in 0..T,M t)=ellPlus*(∫t in 0..T,A t)+
      Cv*η^2*(K*T+(∫t in 0..T,H t)/2):=by
    rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hAi.const_mul ellPlus))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hInner.const_mul (Cv*η^2)))]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hHi.div_const 2)),
      intervalIntegral.integral_div (2:ℝ) H]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  have hIntegral:(∫t in 0..T,W t)≤ellPlus*(∫t in 0..T,A t)+
      Cv*η^2*(K*T+(∫t in 0..T,H t)/2):=by
    have hh:=intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hWI)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hMi) hWB
    exact hh.trans_eq hMiEq
  refine ⟨hWI,hIntegral,?_⟩
  intro hη hTime
  have hh:=mul_le_mul_of_nonneg_left (IntegratedAdaptedTimeCost.squared_time_le hη hTime)
    (mul_nonneg hCv hK)
  dsimp only [K] at hIntegral hh
  nlinarith only [hIntegral,hh]
end EulerLean.Patch.NeutralPairMeanDefectCrossQuotientIntegralC0
