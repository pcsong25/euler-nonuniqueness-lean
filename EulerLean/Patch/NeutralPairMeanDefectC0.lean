import EulerLean.Patch.NeutralPairMeanDefect
import EulerLean.Patch.SourceMeanCenterC0
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Genuine neutral-pair mean defect from original transport and closed C0

Source PDF25--26,80--81. The actual exterior is LITERALLY total velocity
minus the signed pair's canonical field. Original pair transports derive
current probabilities and first moments; actual centroid/mean AC and the
true mean AE jet precede the literal finite-supremum source defect.
Its measurability and L1 follow from closed C0, not joint time infinity.

Genuine ambient derivatives on ONE WHOLE convex region yield the cross-
center bound BEFORE the existing true shared-error/Taylor estimate. The
shared mutual averaging error is RETAINED in the mean defect. Actual
operator norms and current positive moments give nonnegative coefficients
before the finite maximum is bounded, including derivative zeros.
No mean-jet, W measurability/integrability, desired W-bound, current norm,
variance cap or numerical budget is supplied. The honest stopped spatial
C2/gradient/Hessian guards remain separate analytic/geometric inputs.
This is not concentration or simultaneous stopped-regime construction.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairMeanDefectC0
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
    (S:ℝ→Set Plane) (hS:∀t∈Icc (0:ℝ) T,Convex ℝ (S t))
    (hBalls:∀t∈Icc (0:ℝ) T,∀i,Metric.ball (centroid (μ i) t) (2*r)⊆S t)
    (A H:ℝ→ℝ)
    (hC2:∀t∈Icc (0:ℝ) T,∀x∈S t,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField strengths μ u t) x)
    (hA:∀t∈Icc (0:ℝ) T,∀x∈S t,
      ‖fderiv ℝ (ClusterVarianceDynamics.exteriorField strengths μ u t) x‖≤A t)
    (hH:∀t∈Icc (0:ℝ) T,∀i,∀x∈Metric.ball (centroid (μ i) t) (2*r),
      ‖fderiv ℝ (fderiv ℝ (ClusterVarianceDynamics.exteriorField strengths μ u t)) x‖≤H t) :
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
    rw [he]
    abel
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):centroid (μ i) t∈S t:=
    hBalls t ht i (Metric.mem_ball_self (mul_pos (by norm_num) hr))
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
  have hLip:= (hS t htC).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx=>(hC2 t htC x hx).differentiableAt (by norm_num)) (hA t htC)
    (hCenters t htC 1) (hCenters t htC 0)
  have hCross:‖V t (centroid (μ 0) t)-V t (centroid (μ 1) t)‖≤A t*‖separation μ t‖:=hLip
  have hBound (i:Fin 2):=NeutralPairMeanDefect.norm_relative_le_variance_at hr hell (hsep t htC)
    (hrEll.trans (div_le_div_of_nonneg_right (hsep t htC) (by norm_num))) hCur1 hCurTop
    (fun i=>(hp i).2.1) (fun i=>(hp i).2.2.trans (hmass i)) (hcore t htC)
    (fun i x hx=>hC2 t htC x (hBalls t htC i (by simpa only [Metric.mem_ball,dist_eq_norm] using hx)))
    (fun i x hx=>hH t htC i x (by simpa only [Metric.mem_ball,dist_eq_norm] using hx)) hCross i
  have hA0:0≤A t:=(ContinuousLinearMap.opNorm_nonneg _).trans (hA t htC _ (hCenters t htC 0))
  have hH0:0≤H t:=(ContinuousLinearMap.opNorm_nonneg _).trans (hH t htC 0 _ (Metric.mem_ball_self (mul_pos (by norm_num) hr)))
  have hVar0:0≤CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t):=
    add_nonneg (integral_nonneg_of_ae ((hp 0).2.1.mono (fun _ h=>mul_nonneg h (sq_nonneg _))))
      (integral_nonneg_of_ae ((hp 1).2.1.mono (fun _ h=>mul_nonneg h (sq_nonneg _))))
  have hC0:0≤(A t/2)*‖separation μ t‖+(128/ell^3+H t/2)*
      (CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t)):=by positivity
  exact NeutralPairMeanDefect.sourceDefect_le_at hC0 hJet.2 hBound
end EulerLean.Patch.NeutralPairMeanDefectC0
