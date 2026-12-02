import EulerLean.Patch.MaterialSourceNormBounds
import EulerLean.Patch.MaterialDiskForcingTime
import EulerLean.Patch.WienerSourceInitialData
import EulerLean.Patch.TransportedCentroidContinuity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Actual interior C1 material norms and closed spatial caps

Source PDF p.26 (3.15). Actual C1 of the original spatial Jacobian on
an honest OPEN interior neighborhood gives genuine continuity of each
material slice, with the original frozen direction deriv b t. Compact
closed-ball continuity proves BOTH raw essential norms finite BEFORE
real conversion and pointwise domination. The supplied bound is the
literal combined raw supremum on Ioo, unchanged from the old interface.

Only the original spatial Jacobian is assumed continuous on the ENTIRE
closed moving tube. Original centroid continuity and density of Ioo then
extend its spatial cap to both endpoints at fixed physical offsets. No
endpoint material derivative, closed material norm, second center jet,
time infinity, assigned jet or real-norm finiteness oracle is used.

For actual source data, original RLF/transport and the literal disk first
derive initial norms/mass and the genuine essential-support AE carrier.
Strong transport derives the actual raw-centroid C0 before these norm
estimates. The original field, density, radius and clocks are retained.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceInteriorNormBoundsC1
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped ENNReal Topology

theorem bounds_of_continuous_center {r T M:ℝ} (hr:0<r) (hT:0<T) (hM:0≤M)
    {b:ℝ→Plane} (hb:ContinuousOn b (Icc (0:ℝ) T))
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hG:ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) U)
    (hTube:∀t∈Ioo (0:ℝ) T,∀x∈Metric.closedBall (b t) r,(t,x)∈U)
    (hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (b p.1) r})
    (hNorm:(⨆t:Ioo (0:ℝ) T,
      eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r))+
        eLpNorm (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
          ((volume:Measure Plane).restrict (Metric.ball (b t) r)))≤ENNReal.ofReal M):
    (∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (b t) r,‖fderiv ℝ (V t) x‖≤M) ∧
      ∀t∈Ioo (0:ℝ) T,∀x∈Metric.closedBall (b t) r,
        ‖materialJacobian (Function.uncurry V) (deriv b t) (t,x)‖≤M:=by
  have hInterior (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      ∀x∈Metric.closedBall (b t) r,‖fderiv ℝ (V t) x‖≤M ∧
        ‖materialJacobian (Function.uncurry V) (deriv b t) (t,x)‖≤M:=by
    have hp:ContinuousOn (fun x:Plane=>(t,x)) (Metric.closedBall (b t) r):=
      continuousOn_const.prodMk continuousOn_id
    have hJC:ContinuousOn (fderiv ℝ (V t)) (Metric.closedBall (b t) r):=
      hG.continuousOn.comp hp (hTube t ht)
    have hMC:ContinuousOn (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x))
        (Metric.closedBall (b t) r):=
      ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).comp hp (hTube t ht)).clm_apply continuousOn_const
    have hJI:=CompactBallEssentialNorm.memLp_top_ball hr hJC
    have hMI:=CompactBallEssentialNorm.memLp_top_ball hr hMC
    have hCap (x:Plane) (hx:x∈Metric.closedBall (b t) r):
        ‖fderiv ℝ (V t) x‖≤MaterialSourceNormBounds.spatialNorm r b V t ∧
          ‖materialJacobian (Function.uncurry V) (deriv b t) (t,x)‖≤
            MaterialSourceNormBounds.materialNorm r b V t:=by
      constructor
      · rw [MaterialSourceNormBounds.spatialNorm,CompactBallEssentialNorm.toReal_eLpNorm_top_ball_eq hr hJC]
        exact NNReal.coe_le_coe.mpr (CompactBallEssentialNorm.nnnorm_le_closedBallNorm hJC hx)
      · rw [MaterialSourceNormBounds.materialNorm,CompactBallEssentialNorm.toReal_eLpNorm_top_ball_eq hr hMC]
        exact NNReal.coe_le_coe.mpr (CompactBallEssentialNorm.nnnorm_le_closedBallNorm hMC hx)
    have hRaw:(eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r)))+
        eLpNorm (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
          ((volume:Measure Plane).restrict (Metric.ball (b t) r))≤ENNReal.ofReal M:=
      (le_iSup_of_le (⟨t,ht⟩:Ioo (0:ℝ) T) le_rfl).trans hNorm
    have hSum:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
    rw [ENNReal.toReal_add hJI.eLpNorm_ne_top hMI.eLpNorm_ne_top,
      ENNReal.toReal_ofReal hM] at hSum
    change MaterialSourceNormBounds.spatialNorm r b V t+
      MaterialSourceNormBounds.materialNorm r b V t≤M at hSum
    have hA:0≤MaterialSourceNormBounds.spatialNorm r b V t:=ENNReal.toReal_nonneg
    have hB:0≤MaterialSourceNormBounds.materialNorm r b V t:=ENNReal.toReal_nonneg
    intro x hx
    have hh:=hCap x hx
    exact ⟨hh.1.trans (by linarith only [hSum,hB]),hh.2.trans (by linarith only [hSum,hA])⟩
  refine ⟨?_,fun t ht x hx=>(hInterior t ht x hx).2⟩
  intro t ht x hx
  let z:=x-b t
  have hz:z∈Metric.closedBall (0:Plane) r:=by
    simpa only [z,Metric.mem_closedBall,dist_eq_norm,sub_zero] using hx
  have hOffset (s:ℝ):b s+z∈Metric.closedBall (b s) r:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  have hp:ContinuousOn (fun s:ℝ=>(s,b s+z)) (Icc (0:ℝ) T):=
    continuousOn_id.prodMk (hb.add continuousOn_const)
  have hC:ContinuousOn (fun s:ℝ=>‖fderiv ℝ (V s) (b s+z)‖) (Icc (0:ℝ) T):=
    (hJ.comp hp (fun s hs=>⟨hs,hOffset s⟩)).norm
  have hBound:‖fderiv ℝ (V t) (b t+z)‖≤M:=
    le_on_closure (fun s hs=>(hInterior s hs _ (hOffset s)).1)
      (by simpa only [closure_Ioo hT.ne] using hC) continuousOn_const
      (by simpa only [closure_Ioo hT.ne] using ht)
  have he:b t+z=x:=by dsimp only [z];exact add_sub_cancel _ _
  rwa [he] at hBound

theorem source_bounds {r T M η:ℝ} (hr:0<r) (hT:0<T) (hM:0≤M) (hη:0<η)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T μ μ₀ X)
    {b₀:Plane} (hInitial:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀))
    (hSupport:∀t∈Icc (0:ℝ) T,SourceEssentialSupport.essentialSupport (μ t)⊆
      Metric.ball (MaterialDiskForcingTime.firstMoment μ t) (r/4))
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hG:ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) U)
    (hTube:∀t∈Ioo (0:ℝ) T,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) r,(t,x)∈U)
    (hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) T ∧
        p.2∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ p.1) r})
    (hNorm:(⨆t:Ioo (0:ℝ) T,
      eLpNorm (fderiv ℝ (V t)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) r))+
      eLpNorm (fun x=>materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) r)))≤ENNReal.ofReal M):
    ContinuousOn (MaterialDiskForcingTime.firstMoment μ) (Icc (0:ℝ) T) ∧
      (∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) r,
        ‖fderiv ℝ (V t) x‖≤M) ∧
      ∀t∈Ioo (0:ℝ) T,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) r,
        ‖materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)‖≤M:=by
  have hInit:=WienerSourceInitialData.initial_properties hT.le hη hflow htransport hInitial
  have hCarrier:=WienerSourceInitialData.carrier_of_essential_support hT.le hη hflow htransport hInitial hSupport
  have hb:ContinuousOn (MaterialDiskForcingTime.firstMoment μ) (Icc (0:ℝ) T):=
    continuousOn_iff_continuous_domRestrict.mpr
      (TransportedCentroidContinuity.continuous_centroid (by positivity:0≤r/4)
        hflow htransport (hInit.1 1) (hInit.1 ⊤) hInit.2.2 hCarrier)
  exact ⟨hb,bounds_of_continuous_center hr hT hM hb hU hG hTube hJ hNorm⟩

end EulerLean.Patch.SourceInteriorNormBoundsC1
