import EulerLean.Patch.MaterialSourceNormBounds
import EulerLean.Patch.MaterialDiskForcingTime
import EulerLean.Patch.WienerSourceInitialData
import EulerLean.Patch.TransportedCentroidContinuity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Source material norms without endpoint derivative conventions

Source PDF26 (3.15). A raw combined supremum is required ONLY at interior
times. Both actual spatial slices have finite norms there before real
conversion. The material estimate is retained only in the interior.
Continuity of the original spatial Jacobian along a continuous center
extends its bound to both endpoints at each fixed offset, by density of
the open time interval. No endpoint derivative of the center is used.

For actual source data, the literal disk and exact transport derive all
initial norms and mass. The true provisional essential support gives an
AE closed carrier; actual strong transport then proves centroid
continuity. Thus the final source theorem assumes no center continuity,
current norm, velocity regularity, speed or endpoint-jet certificate.
The SAME closed spatial radius and original density/field are retained.
-/

noncomputable section
namespace EulerLean.Patch.SourceInteriorNormBounds
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped ENNReal Topology

theorem bounds_of_continuous_center {r T M:ℝ} (hr:0<r) (hT:0<T) (hM:0≤M)
    {b:ℝ→Plane} (hb:ContinuousOn b (Icc (0:ℝ) T))
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hTube:∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (b t) r,(t,x)∈U)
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
    have hProp:=MaterialSourceNormBounds.slice_properties hr hU hV (hTube t (Ioo_subset_Icc_self ht))
    have hRaw:(eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r)))+
        eLpNorm (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
          ((volume:Measure Plane).restrict (Metric.ball (b t) r))≤ENNReal.ofReal M:=
      (le_iSup_of_le (⟨t,ht⟩:Ioo (0:ℝ) T) le_rfl).trans hNorm
    have hSum:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
    rw [ENNReal.toReal_add hProp.1.eLpNorm_ne_top hProp.2.1.eLpNorm_ne_top,
      ENNReal.toReal_ofReal hM] at hSum
    change MaterialSourceNormBounds.spatialNorm r b V t+
      MaterialSourceNormBounds.materialNorm r b V t≤M at hSum
    have hA:0≤MaterialSourceNormBounds.spatialNorm r b V t:=ENNReal.toReal_nonneg
    have hB:0≤MaterialSourceNormBounds.materialNorm r b V t:=ENNReal.toReal_nonneg
    intro x hx
    have hh:=hProp.2.2 x hx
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
  have hJ:=SourceExteriorNormRegularity.contDiffOn_spatialJacobian hU hV
  have hC:ContinuousOn (fun s:ℝ=>‖fderiv ℝ (V s) (b s+z)‖) (Icc (0:ℝ) T):=
    (hJ.continuousOn.comp hp (fun s hs=>hTube s hs _ (hOffset s))).norm
  have hBound:‖fderiv ℝ (V t) (b t+z)‖≤M:=
    le_on_closure (fun s hs=>(hInterior s hs _ (hOffset s)).1)
      (by simpa only [closure_Ioo hT.ne] using hC) continuousOn_const
      (by simpa only [closure_Ioo hT.ne] using ht)
  have he:b t+z=x:=by dsimp only [z];abel
  rwa [he] at hBound

theorem source_bounds {r T M η:ℝ} (hr:0<r) (hT:0<T) (hM:0≤M) (hη:0<η)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T μ μ₀ X)
    {b₀:Plane} (hInitial:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀))
    (hSupport:∀t∈Icc (0:ℝ) T,SourceEssentialSupport.essentialSupport (μ t)⊆
      Metric.ball (MaterialDiskForcingTime.firstMoment μ t) (r/4))
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hTube:∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) r,(t,x)∈U)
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
  exact ⟨hb,bounds_of_continuous_center hr hT hM hb hU hV hTube hNorm⟩

end EulerLean.Patch.SourceInteriorNormBounds
