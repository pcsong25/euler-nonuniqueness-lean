import EulerLean.Patch.NeutralPairEnergyRateC1
import EulerLean.Patch.MatchingRigidEnergyLocalC1
import EulerLean.Patch.InteriorScalarTransportFTC
import EulerLean.Patch.NeutralPairVarianceConcentration
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The original neutral-pair energy law from genuine interior C1 data

Source PDF25,80--81. Qualitative local matching calculus first gives
closed energy C0, compact-interior AC and true radial jets. BOTH actual
weighted P rows precede the identity with the SAME original pair energy.
The common mutual translation cancels in the genuine pair rate BEFORE
its A+B bound. Actual variance C0 and the honest full technical budget
give a genuine integrable majorant without an improved variance input.
Endpoint-safe FTC gives closed AC and every-time energy identities.
No P time jet, W budget, integral of |K(d)| or concentration is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairEnergyTransportC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open NeutralPairCentroidDynamics NeutralPairEnergyTransport MaterialStreamHessian
open scoped ENNReal Topology

theorem energy_transport {T:ℝ} (hT:0<T) (η:ℝ)
    (μ:Fin 2→ℝ→Plane→ℝ) (μ₀:Fin 2→Plane→ℝ)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1) (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hu:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    {U:ℝ} (hU:0≤U) (hspeed:∀t∈Icc (0:ℝ) T,∀x:Plane,‖u t x‖≤U)
    {R r ell:ℝ} (hr:0<r) (hRr:R<r) (hell:0<ell) (hrl:r≤ell/8)
    (hs:∀t∈Icc (0:ℝ) T,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers μ i t) R→μ i t x=0)
    (hsep:∀t∈Icc (0:ℝ) T,ell≤‖separation μ t‖)
    {P:ℝ×Plane→ℝ} (hP:Continuous P)
    (hPSlice:∀t:ℝ,ContDiff ℝ (⊤:ℕ∞) (fun x=>P (t,x)))
    (hV:∀i,ContDiffOn ℝ 1 (Function.uncurry (exterior μ u))
      {p:ℝ×Plane|p.1∈Ioo (0:ℝ) T ∧ p.2∈Metric.ball (centers μ i p.1) (3*r)})
    (hG:∀i,ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (exterior μ u)))
      {p:ℝ×Plane|p.1∈Ioo (0:ℝ) T ∧ p.2∈Metric.ball (centers μ i p.1) (3*r)})
    (hSlice:∀i t,t∈Ioo (0:ℝ) T→ContDiffOn ℝ (⊤:ℕ∞) (exterior μ u t)
      (Metric.ball (centers μ i t) (3*r)))
    (hdiv:∀i t,t∈Ioo (0:ℝ) T→∀x∈Metric.ball (centers μ i t) (3*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (exterior μ u t) x).toLinearMap=0)
    (hmatch:∀i t,t∈Ioo (0:ℝ) T→∀x∈Metric.ball (centers μ i t) (3*r),
      perp (gradient (fun z=>P (t,z)) x)=exterior μ u t x)
    (A B H:ℝ→ℝ)
    (hAM:AEStronglyMeasurable A ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hBM:AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hA0:∀t∈Icc (0:ℝ) T,0≤A t) (hB0:∀t∈Icc (0:ℝ) T,0≤B t)
    (hH0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤H t)
    (hDB:∀t∈Ioo (0:ℝ) T,∀i j x,‖x-centers μ j t‖<2*r→
      ‖materialJacobian (Function.uncurry (exterior μ u)) (pointVelocity μ u t i) (t,x)‖≤B t)
    (hCross:∀t∈Ioo (0:ℝ) T,
      ‖exterior μ u t (centroid (μ 0) t)-exterior μ u t (centroid (μ 1) t)‖≤A t*‖separation μ t‖)
    (hBudgetI:Integrable (NeutralPairVarianceConcentration.budget A B H)
      ((volume:Measure ℝ).restrict (Icc 0 T))) :
    IntervalClusterEnergy.EnergyLaw T (NeutralPairEnergyTransport.energy η μ P)
      (NeutralPairEnergyRateC1.radialSourceRate μ u) ∧
    (∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      |NeutralPairEnergyRateC1.radialSourceRate μ u t|≤(1+128/ell^2)*(A t+B t)*
        (∑i,CorrectedEnergyStatic.variance (μ i t))) ∧
    ContinuousOn (fun t=>∑i,CorrectedEnergyStatic.variance (μ i t)) (Icc (0:ℝ) T) := by
  let Q:=NeutralPairEnergyTransport.energy η μ P
  let Q₀:=RigidClusterEnergyTransport.energy η strengths μ P (fun _=>0)
  let q:=NeutralPairEnergyRateC1.radialSourceRate μ u
  let G:=1+128/ell^2
  let Ivar:=fun t=>∑i,CorrectedEnergyStatic.variance (μ i t)
  have hsep' (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:Fin 2) (hne:i≠j):
      ell≤‖centers μ i t-centers μ j t‖ := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hsep t ht
    · change ell≤‖centroid (μ 1) t-centroid (μ 0) t‖
      rw [norm_sub_rev]
      exact hsep t ht
    · exact (hne rfl).elim
  have hz:AbsolutelyContinuousOnInterval (fun _:ℝ=>(0:ℝ)) 0 T:=
    (contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>(0:ℝ))).contDiffOn.absolutelyContinuousOnInterval
  have hLocal:=MatchingRigidEnergyLocalC1.energy_transport_local hT η strengths μ μ₀ hflow
    htransport h1 hTop hmass hc (by norm_num [Fin.sum_univ_two,strengths]) hμ hu hU hspeed
    hr hRr hell hs hsep' hP hPSlice hV hSlice hdiv hmatch (fun _=>0) (fun _=>0) hz
  have hp (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hRows (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      Integrable (fun x:Plane=>μ i t x*P (t,x)) volume :=
    CenteredDensityEstimate.integrable_weighted (hp t ht i).2.1 (hs t ht i)
      (hP.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hEnergyEq (t:ℝ) (ht:t∈Icc (0:ℝ) T):Q t=Q₀ t := by
    change NeutralPairEnergyTransport.energy η μ P t=
      RigidClusterEnergyTransport.energy η strengths μ P (fun _=>0) t
    simp only [RigidClusterEnergyTransport.energy,zero_div,zero_mul,add_zero]
    exact energy_eq_cluster η μ P t (hRows t ht)
  have hRateEq (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      RigidEnergyRateEstimateC1.radialSourceRate strengths μ u P (fun _=>0) (fun _=>0) (fun _=>0) t=q t := by
    have he:RigidEnergyRateEstimateC1.radialSourceRate strengths μ u P
        (fun _=>0) (fun _=>0) (fun _=>0) t=ClusterSourceEnergyRateC1.radialSourceRate strengths μ u P t := by
      simp only [RigidEnergyRateEstimateC1.radialSourceRate,ClusterSourceEnergyRateC1.radialSourceRate,
        RigidEnergyCorrection.relativeVelocity,deriv_const,zero_smul,sub_zero,zero_div,zero_mul,add_zero]
    rw [he]
    exact NeutralPairEnergyRateC1.cluster_rate_eq
      (fun i=>(hp t (Ioo_subset_Icc_self ht) i).1)
      (fun i=>(hp t (Ioo_subset_Icc_self ht) i).2.1)
      (fun i=>hmatch i t ht _ (Metric.mem_ball_self (by positivity)))
  have hQC:ContinuousOn Q (Icc (0:ℝ) T):=
    hLocal.2.1.congr (fun t ht=>hEnergyEq t ht)
  have hQlocal:∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→AbsolutelyContinuousOnInterval Q a b := by
    intro a ha b hb hab
    have hSub:uIcc a b⊆Icc (0:ℝ) T := by
      rw [uIcc_of_le hab]
      exact Icc_subset_Icc ha.1.le hb.2.le
    exact absolutelyContinuousOnInterval_congr (hLocal.2.2.1 a ha b hb hab)
      (fun t ht=>(hEnergyEq t (hSub ht)).symm)
  have hQD:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt Q (q t) t := by
    filter_upwards [hLocal.2.2.2.1,ae_restrict_mem measurableSet_Ioo] with t hdt ht
    rw [hRateEq t ht] at hdt
    apply hdt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hsTime
    exact hEnergyEq s (Ioo_subset_Icc_self hsTime)
  have hbC (i:Fin 2):ContinuousOn (centers μ i) (Icc (0:ℝ) T):=
    (hLocal.1 i).continuousOn.mono Icc_subset_uIcc
  have hBound:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),|q t|≤G*(A t+B t)*Ivar t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hCyl (i:Fin 2):=MovingBallInteriorCylinder.exists_two_three (hbC i) ht hr
    choose J hJ htJ hJS hJT using hCyl
    have hVC (i:Fin 2):ContDiffOn ℝ 1 (Function.uncurry (exterior μ u))
        (J i×ˢMetric.ball (centers μ i t) (2*r)):=(hV i).mono (hJT i)
    have hGC (i:Fin 2):ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (exterior μ u)))
        (J i×ˢMetric.ball (centers μ i t) (2*r)):=(hG i).mono (hJT i)
    have hSC (i:Fin 2) (s:ℝ) (hsJ:s∈J i):ContDiffOn ℝ (⊤:ℕ∞) (exterior μ u s)
        (Metric.ball (centers μ i t) (2*r)):=
      (hSlice i s (hJS i hsJ)).mono (fun x hx=>
        (hJT i (show (s,x)∈J i×ˢMetric.ball (centers μ i t) (2*r) from ⟨hsJ,hx⟩)).2)
    have hDC (i:Fin 2) (s:ℝ) (hsJ:s∈J i) (x:Plane) (hx:x∈Metric.ball (centers μ i t) (2*r)):
        LinearMap.trace ℝ Plane (spatialJacobian (Function.uncurry (exterior μ u)) (s,x)).toLinearMap=0:=
      hdiv i s (hJS i hsJ) x
        (hJT i (show (s,x)∈J i×ˢMetric.ball (centers μ i t) (2*r) from ⟨hsJ,hx⟩)).2
    have hso (i:Fin 2):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) r→μ i t x=0 := by
      filter_upwards [hs t (Ioo_subset_Icc_self ht) i] with x hx
      exact fun hout=>hx (fun hin=>hout (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRr)))
    have he:=NeutralPairEnergyRateC1.rate_bound_at hr hell (hsep t (Ioo_subset_Icc_self ht))
      (hrl.trans (div_le_div_of_nonneg_right (hsep t (Ioo_subset_Icc_self ht)) (by norm_num)))
      (hA0 t (Ioo_subset_Icc_self ht)) (hB0 t (Ioo_subset_Icc_self ht))
      (fun i=>(hp t (Ioo_subset_Icc_self ht) i).1)
      (fun i=>(hp t (Ioo_subset_Icc_self ht) i).2.1)
      (fun i=>(hp t (Ioo_subset_Icc_self ht) i).2.2.1)
      (fun i=>(hp t (Ioo_subset_Icc_self ht) i).2.2.2) hso J hJ htJ hVC hGC hSC hDC
      (hDB t ht) (hCross t ht)
    simpa only [G,q,Ivar,Fin.sum_univ_two] using he.2
  have hABI:Integrable (fun t=>A t+B t) ((volume:Measure ℝ).restrict (Icc 0 T)) := by
    apply hBudgetI.mono_nonneg (hAM.add hBM)
    · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht=>add_nonneg (hA0 t ht) (hB0 t ht)
    · filter_upwards [hH0] with t hHt
      change A t+B t≤A t+B t+H t+H t^2
      exact (le_add_of_nonneg_right hHt).trans (le_add_of_nonneg_right (sq_nonneg (H t)))
  have hMajor:Integrable (fun t=>G*(A t+B t)*Ivar t) ((volume:Measure ℝ).restrict (Icc 0 T)):=
    IntegrableOn.mul_continuousOn (hABI.const_mul G) hLocal.2.2.2.2.2 isCompact_Icc
  have hEq:deriv Q=ᵐ[(volume:Measure ℝ).restrict (Icc 0 T)] q := by
    have hh:=hQD.mono fun t ht=>ht.deriv
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hqM:AEStronglyMeasurable q ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (aestronglyMeasurable_deriv Q _).congr hEq
  have hBoundC:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),|q t|≤G*(A t+B t)*Ivar t := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hBound
  have hqI:Integrable q ((volume:Measure ℝ).restrict (Icc 0 T)):=
    hMajor.mono' hqM (by simpa only [Real.norm_eq_abs] using hBoundC)
  have hClosed:=InteriorScalarTransportFTC.closed_regularity hT.le hQC hQlocal hQD hqI
  exact ⟨⟨hqI,hClosed.1,hQD,hClosed.2⟩,hBound,hLocal.2.2.2.2.2⟩

end EulerLean.Patch.NeutralPairEnergyTransportC1
