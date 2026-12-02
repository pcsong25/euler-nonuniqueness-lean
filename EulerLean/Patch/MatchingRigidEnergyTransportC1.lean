import EulerLean.Patch.MatchingRigidEnergyLocalC1
import EulerLean.Patch.RotationCost
import EulerLean.Patch.InteriorScalarTransportFTC
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The original rigid energy law from the genuine source budget

Source PDF pp.76--77. Original flow transport and actual matching C1
calculus give CLOSED rigid-energy C0, local interior AC and true radial
AE jets BEFORE the global rate budget. The SAME flow independently gives
total variance AC/C0. Actual selected-time material estimates and the
source rotation budget therefore give an integrable G*k*totalVariance
majorant, without using the desired concentration bound.

Actual derivative measurability transfers through the proved AE jet;
global radial-rate L1 follows before endpoint-safe FTC supplies CLOSED
AC and EVERY original-time energy identity. No raw Pe time jet, endpoint
material derivative, global rate/law, or variance-concentration oracle
is an input. Material B retains independent frozen/receiving indices.
-/

noncomputable section
namespace EulerLean.Patch.MatchingRigidEnergyTransportC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport MaterialStreamHessian
open scoped ENNReal Topology

theorem energy_transport {ι:Type*} [Fintype ι] [LinearOrder ι] {T:ℝ} (hT:0<T)
    (η:ℝ) (ε:ι→ℝ) (μ:ι→ℝ→Plane→ℝ) (μ₀:ι→Plane→ℝ)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1) (hc:∀i,HasCompactSupport (μ₀ i))
    (hε:∀i,|ε i|=1) (hεsum:∑i,ε i=0)
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hu:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    {U:ℝ} (hU:0≤U) (hspeed:∀t∈Icc (0:ℝ) T,∀x:Plane,‖u t x‖≤U)
    {R r ell:ℝ} (hr:0<r) (hRr:R<r) (hell:0<ell) (hrl:r≤ell/8)
    (hs:∀t∈Icc (0:ℝ) T,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers μ i t) R→μ i t x=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀i j,i≠j→ell≤‖centers μ i t-centers μ j t‖)
    {P:ℝ×Plane→ℝ} (hP:Continuous P)
    (hPSlice:∀t:ℝ,ContDiff ℝ (⊤:ℕ∞) (fun x=>P (t,x)))
    (hV:∀i,ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p:ℝ×Plane|p.1∈Ioo (0:ℝ) T ∧ p.2∈Metric.ball (centers μ i p.1) (3*r)})
    (hG:∀i,ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      {p:ℝ×Plane|p.1∈Ioo (0:ℝ) T ∧ p.2∈Metric.ball (centers μ i p.1) (3*r)})
    (hSlice:∀i t,t∈Ioo (0:ℝ) T→ContDiffOn ℝ (⊤:ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
      (Metric.ball (centers μ i t) (3*r)))
    (hdiv:∀i t,t∈Ioo (0:ℝ) T→∀x∈Metric.ball (centers μ i t) (3*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap=0)
    (hmatch:∀i t,t∈Ioo (0:ℝ) T→∀x∈Metric.ball (centers μ i t) (3*r),
      perp (gradient (fun z=>P (t,z)) x)=ClusterVarianceDynamics.exteriorField ε μ u t x)
    (c a:ℝ→Plane) {Ω:ℝ→ℝ} (hΩ:AbsolutelyContinuousOnInterval Ω 0 T)
    (A B H:ℝ→ℝ) {C0:ℝ} (hC0:0≤C0)
    (hAm:AEStronglyMeasurable A ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hBm:AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hHm:AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hWm:AEStronglyMeasurable (fun t=>(RigidEnergyRateEstimate.defectBound ε μ P c a Ω t:ℝ))
      ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hA0:∀t∈Icc (0:ℝ) T,0≤A t) (hB0:∀t∈Icc (0:ℝ) T,0≤B t)
    (hH0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤H t)
    (hΩbound:∀t∈Icc (0:ℝ) T,|Ω t|≤C0)
    (hDA:∀t∈Ioo (0:ℝ) T,∀i x,‖x-centers μ i t‖<2*r→
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖≤A t)
    (hDB:∀t∈Ioo (0:ℝ) T,∀i j x,‖x-centers μ j t‖<2*r→
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
          (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t,x)‖≤B t)
    (hBudgetI:Integrable (RotationCost.budget A B H
      (fun t=>(RigidEnergyRateEstimate.defectBound ε μ P c a Ω t:ℝ)) Ω)
      ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hBudget:(∫t in 0..T,RotationCost.budget A B H
      (fun t=>(RigidEnergyRateEstimate.defectBound ε μ P c a Ω t:ℝ)) Ω t)≤C0) :
    IntervalClusterEnergy.EnergyLaw T (RigidClusterEnergyTransport.energy η ε μ P Ω)
      (RigidEnergyRateEstimateC1.radialSourceRate ε μ u P c a Ω) ∧
      (∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
        |RigidEnergyRateEstimateC1.radialSourceRate ε μ u P c a Ω t|≤
          (1+256*(Fintype.card ι:ℝ)^2/ell^3)*
          RotationCost.cost A B (fun s=>(RigidEnergyRateEstimate.defectBound ε μ P c a Ω s:ℝ)) Ω t*
          (∑i,CorrectedEnergyStatic.variance (μ i t))) ∧
      ContinuousOn (fun t=>∑i,CorrectedEnergyStatic.variance (μ i t)) (Icc (0:ℝ) T) := by
  let Q:=RigidClusterEnergyTransport.energy η ε μ P Ω
  let q:=RigidEnergyRateEstimateC1.radialSourceRate ε μ u P c a Ω
  let V:=Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)
  let G:=1+256*(Fintype.card ι:ℝ)^2/ell^3
  let W:=fun t=>(RigidEnergyRateEstimate.defectBound ε μ P c a Ω t:ℝ)
  let k:=RotationCost.cost A B W Ω
  let Ivar:=fun t=>∑i,CorrectedEnergyStatic.variance (μ i t)
  have hLocal:=MatchingRigidEnergyLocalC1.energy_transport_local hT η ε μ μ₀ hflow htransport
    h1 hTop hmass hc hεsum hμ hu hU hspeed hr hRr hell hs hsep hP hPSlice hV hSlice hdiv hmatch c a hΩ
  have hbC (i:ι) : ContinuousOn (centers μ i) (Icc (0:ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hLocal.1 i).continuousOn
  have hp (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hBound : ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),|q t|≤G*k t*Ivar t := by
    filter_upwards [hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hut htm
    have ht:=Ioo_subset_Icc_self htm
    have hcyl (i:ι) := MovingBallInteriorCylinder.exists_two_three (hbC i) htm hr
    choose J hJ htJ hJS hJT using hcyl
    have hVC (i:ι) : ContDiffOn ℝ 1 V (J i ×ˢ Metric.ball (centers μ i t) (2*r)) := (hV i).mono (hJT i)
    have hGC (i:ι) : ContDiffOn ℝ 1 (spatialJacobian V) (J i ×ˢ Metric.ball (centers μ i t) (2*r)) :=
      (hG i).mono (hJT i)
    have hSC (i:ι) (s:ℝ) (hsJ:s∈J i) : ContDiffOn ℝ (⊤:ℕ∞)
        (ClusterVarianceDynamics.exteriorField ε μ u s) (Metric.ball (centers μ i t) (2*r)) :=
      (hSlice i s (hJS i hsJ)).mono (fun x hx=>(hJT i (show (s,x)∈J i ×ˢ Metric.ball (centers μ i t) (2*r) from ⟨hsJ,hx⟩)).2)
    have hDC (i:ι) (s:ℝ) (hsJ:s∈J i) (x:Plane) (hx:x∈Metric.ball (centers μ i t) (2*r)) :
        LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap=0 :=
      hdiv i s (hJS i hsJ) x (hJT i (show (s,x)∈J i ×ˢ Metric.ball (centers μ i t) (2*r) from ⟨hsJ,hx⟩)).2
    have hsr (i:ι) : ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers μ i t) r→μ i t x=0 := by
      filter_upwards [hs t ht i] with x hx
      exact fun hn=>hx (fun hin=>hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRr)))
    have hCenter (i:ι) : perp (gradient (fun x=>P (t,x)) (centers μ i t))=V (t,centers μ i t) :=
      hmatch i t htm _ (Metric.mem_ball_self (by positivity))
    exact RigidEnergyRateEstimateC1.source_rate_bound_at ε μ u P c a Ω t hε
      (fun i=>(hp t ht i).1) (fun i=>(hp t ht i).2.1) (fun i=>(hp t ht i).2.2.1)
      (fun i=>(hp t ht i).2.2.2) hut (hspeed t ht) hr hell hrl (hA0 t ht) (hB0 t ht)
      hsr (hsep t ht) J hJ htJ hVC hGC hSC hDC hCenter
      (fun i x hx=>hDA t htm i x (by
        have hh:=Metric.mem_ball.mp hx
        rw [dist_eq_norm] at hh
        linarith)) (hDB t htm)
  have hCost:=RotationCost.cost_integrable_and_integral_bound hT.le hΩ hC0 hAm hBm hHm hWm
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht=>hA0 t ht)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht=>hB0 t ht) hH0
    (Eventually.of_forall fun t=>(RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg)
    hBudgetI hΩbound hBudget
  have hMajor : Integrable (fun t=>G*k t*Ivar t) ((volume:Measure ℝ).restrict (Icc 0 T)) :=
    IntegrableOn.mul_continuousOn (hCost.1.const_mul G) hLocal.2.2.2.2.2 isCompact_Icc
  have hEq : deriv Q=ᵐ[(volume:Measure ℝ).restrict (Icc 0 T)] q := by
    have hh:=hLocal.2.2.2.1.mono fun t ht=>ht.deriv
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hqASM : AEStronglyMeasurable q ((volume:Measure ℝ).restrict (Icc 0 T)) :=
    (aestronglyMeasurable_deriv Q _).congr hEq
  have hBoundC : ∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),|q t|≤G*k t*Ivar t := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hBound
  have hqI : Integrable q ((volume:Measure ℝ).restrict (Icc 0 T)) :=
    hMajor.mono' hqASM (by simpa only [Real.norm_eq_abs] using hBoundC)
  have hClosed:=InteriorScalarTransportFTC.closed_regularity hT.le hLocal.2.1 hLocal.2.2.1 hLocal.2.2.2.1 hqI
  exact ⟨⟨hqI,hClosed.1,hLocal.2.2.2.1,hClosed.2⟩,hBound,hLocal.2.2.2.2.2⟩

end EulerLean.Patch.MatchingRigidEnergyTransportC1
