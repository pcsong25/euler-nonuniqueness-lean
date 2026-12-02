import EulerLean.Patch.NeutralPairMeanDefect
import EulerLean.Patch.SourceMeanCenterC0
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual neutral-pair mean defect from the source cross-center quotient

Source PDF25,80--81. SAME original transport and initial probability
norms derive current data, BOTH first moments, mean AC and its true AE
jet before the literal relative defect. Closed C0 gives actual W ASM/L1.
Only per-receiver ambient C2/Hessian bounds and the genuine cross-center
quotient are used. The common -K(d) cancels; the shared averaging error
is retained. No whole connecting-region gradient bound, mean jet,
desired W estimate, variance cap or material time jet is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairMeanDefectCrossQuotientC0
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem source_data {T r ell:ℝ} (hT:0<T) (hr:0<r) (hell:0<ell) (hrEll:r≤ell/8)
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
        ClusterVarianceDynamics.exteriorField strengths μ u t (centroid (μ 1) t)‖≤A t*‖separation μ t‖) :
    let V:=ClusterVarianceDynamics.exteriorField strengths μ u
    let c:=SourceMeanCenter.center μ
    let W:=fun t=>(PrescribedExteriorTransport.sourceDefect strengths μ V c (deriv c) (fun _=>0) t:ℝ)
    (∀t∈Icc (0:ℝ) T,∀i,Integrable (fun x:Plane=>μ i t x • x) volume) ∧
    (∀i,AbsolutelyContinuousOnInterval (centroid (μ i)) 0 T) ∧
    AbsolutelyContinuousOnInterval c 0 T ∧
    ContinuousOn (Function.uncurry V) (Icc (0:ℝ) T×ˢuniv) ∧
    AEStronglyMeasurable W ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable W ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt c (NeutralPairMeanDefect.meanRate μ V t) t ∧
      deriv c t=NeutralPairMeanDefect.meanRate μ V t) ∧
    ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      W t≤(A t/2)*‖separation μ t‖+(128/ell^3+H t/2)*
        (CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t)) := by
  dsimp only
  let V:=ClusterVarianceDynamics.exteriorField strengths μ u
  have hPairC:=(TransportedClusterCanonicalRegularity.source_field_inputs hT.le strengths hflow htr h1 hTop).1
  have hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) T×ˢuniv):=huC.sub hPairC
  have hField (t:ℝ) (_ht:t∈Icc (0:ℝ) T) (x:Plane):
      u t x=canonicalVelocity (fun y=>μ 0 t y-μ 1 t y) x+V t x:=by
    have he:ClusterVarianceDynamics.clusterVorticity strengths μ t=(fun y=>μ 0 t y-μ 1 t y):=
      vorticity_eq (fun i=>μ i t)
    dsimp only [V,ClusterVarianceDynamics.exteriorField]
    rw [he,←add_sub_assoc,add_sub_cancel_left]
  have hSepAll (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:Fin 2) (hji:j≠i):
      ell≤‖centers μ i t-centers μ j t‖:=by
    fin_cases i <;> fin_cases j
    · exact False.elim (hji rfl)
    · exact hsep t ht
    · change ell≤‖centroid (μ 1) t-centroid (μ 0) t‖
      rw [norm_sub_rev]
      exact hsep t ht
    · exact False.elim (hji rfl)
  have hΩ:AbsolutelyContinuousOnInterval (fun _:ℝ=>(0:ℝ)) 0 T:=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hSource:=SourceMeanCenterC0.transported_source_data strengths hT hell hflow htr h1 hc hμ hu hU hSpeed
    hSepAll hΩ (S:=fun _=>Icc (0:ℝ) T×ˢ(univ:Set Plane)) (fun _=>hVC) (fun t ht _=>⟨ht,mem_univ _⟩)
  obtain ⟨hb,hMean,_,_,_,_,hWmeas,hWI⟩:=hSource
  have hMeanJet:=NeutralPairMeanDefect.transported_mean_derivative hT hflow htr h1 hTop hpos hmass hc hμ hu hU hSpeed hField
  have hFirst (i:Fin 2):=(IntervalCentroidTransport.centroid_transport hT hflow (htr i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hSpeed).2.2.2.2
  refine ⟨fun t ht i=>hFirst i t ht,hb,hMean,hVC,hWmeas,hWI,hMeanJet.2,?_⟩
  filter_upwards [hMeanJet.2,ae_restrict_mem measurableSet_Ioo] with t hJet ht
  have htC:=Ioo_subset_Icc_self ht
  have hp (i:Fin 2):=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
    (htr i t htC) (memLp_one_iff_integrable.mp (h1 i)) (hpos i)
  have hCur1 (i:Fin 2):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (h1 i) t htC).1
  have hCurTop (i:Fin 2):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t htC).1
  have hBound (i:Fin 2):=NeutralPairMeanDefect.norm_relative_le_variance_at hr hell (hsep t htC)
    (hrEll.trans (div_le_div_of_nonneg_right (hsep t htC) (by norm_num))) hCur1 hCurTop
    (fun i=>(hp i).2.1) (fun i=>(hp i).2.2.trans (hmass i)) (hcore t htC)
    (fun i x hx=>hC2 t htC i x (by simpa only [Metric.mem_ball,dist_eq_norm] using hx))
    (fun i x hx=>hH t htC i x (by simpa only [Metric.mem_ball,dist_eq_norm] using hx)) (hCross t htC) i
  have hH0:0≤H t:=(ContinuousLinearMap.opNorm_nonneg _).trans (hH t htC 0 _ (Metric.mem_ball_self (mul_pos (by norm_num) hr)))
  have hVar0:0≤CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t):=
    add_nonneg (integral_nonneg_of_ae ((hp 0).2.1.mono (fun _ h=>mul_nonneg h (sq_nonneg _))))
      (integral_nonneg_of_ae ((hp 1).2.1.mono (fun _ h=>mul_nonneg h (sq_nonneg _))))
  have hAt0:0≤A t:=hA0 t htC
  have hC0:0≤(A t/2)*‖separation μ t‖+(128/ell^3+H t/2)*
      (CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t)):=by positivity
  exact NeutralPairMeanDefect.sourceDefect_le_at hC0 hJet.2 hBound
end EulerLean.Patch.NeutralPairMeanDefectCrossQuotientC0
