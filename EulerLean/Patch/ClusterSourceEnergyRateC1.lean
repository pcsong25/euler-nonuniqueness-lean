import EulerLean.Patch.MatchingPotentialMomentRateC1
import EulerLean.Patch.LocalStreamExternalRateCancellation
import EulerLean.Patch.PointKernelRateMatching
import EulerLean.Patch.IntervalMatchingCenteredPotentialEnergyLocal

/-!
# The original natural energy rate is the true radial source rate

Source PDF p.76, equation (7.3). Actual original potential-difference
material rates, genuine local-stream kinetic-work cancellation and the
pure point-pair identity are proved BEFORE finite signed cancellation.
The SAME actual centroid jets then supply the internal/exterior error
split. The original energy and its natural rate are retained; no raw
prescribed-potential time jet, desired cancellation or energy law is input.
-/

noncomputable section
namespace EulerLean.Patch.ClusterSourceEnergyRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedTimeDerivative
open scoped Topology ENNReal

def radialSourceRate {ι:Type*} [Fintype ι] [DecidableEq ι]
    (ε:ι→ℝ) (μ:ι→ℝ→Plane→ℝ) (u:ℝ→Plane→Plane) (P:ℝ×Plane→ℝ) (t:ℝ) : ℝ :=
  -(∑i,ε i*CenteredStreamRate.centeredRate (μ i t)
    (ParametricStreamFunction.stream (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (centers μ i t))
    (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t
    (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))-
  ∑i,ε i*inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
    (CentroidDynamics.internalError ε μ i t)

theorem naturalRate_eq_radial {ι:Type*} [Fintype ι] [DecidableEq ι]
    (ε:ι→ℝ) (μ:ι→ℝ→Plane→ℝ) (u:ℝ→Plane→Plane) (P:ℝ×Plane→ℝ) (t:ℝ)
    (h1:∀i,MemLp (μ i t) 1 volume) (hTop:∀i,MemLp (μ i t) ⊤ volume)
    (hmass:∀i,(∫x:Plane,μ i t x)=1)
    (hu:AEStronglyMeasurable (u t) volume) {U:ℝ} (hspeed:∀x:Plane,‖u t x‖≤U)
    {r:ℝ} (hr:0<r)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) r→μ i t x=0)
    (hb:∀i,HasDerivAt (centers μ i) (centroidRate (μ i) u t) t)
    (I:ι→Set ℝ) (hI:∀i,IsOpen (I i)) (htI:∀i,t∈I i)
    (hV:∀i,ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (I i ×ˢ Metric.ball (centers μ i t) (2*r)))
    (hSlice:∀i s,s∈I i→ContDiffOn ℝ (⊤:ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u s)
      (Metric.ball (centers μ i t) (2*r)))
    (hdiv:∀i s,s∈I i→∀x∈Metric.ball (centers μ i t) (2*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u s) x).toLinearMap=0)
    (hP:∀i s,s∈I i→DifferentiableOn ℝ (fun x=>P (s,x)) (Metric.ball (centers μ i t) (2*r)))
    (hmatch:∀i s,s∈I i→∀x∈Metric.ball (centers μ i t) (2*r),
      perp (gradient (fun z=>P (s,z)) x)=ClusterVarianceDynamics.exteriorField ε μ u s x) :
    IntervalMatchingCenteredPotentialEnergyLocal.naturalRate ε μ u P t=radialSourceRate ε μ u P t := by
  let V:=Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)
  let b:=centers μ
  let Q:=fun i=>ParametricStreamFunction.stream V (b i t)
  let W:=fun i=>(∫x:Plane,μ i t x*inner ℝ (perp (u t x)) (V (t,x)))
  let T:=fun i=>(∫x:Plane,μ i t x*CenteredStreamRate.timePartial (Q i) t x)-
    CenteredStreamRate.timePartial (Q i) t (b i t)
  have hActive (i:ι) : ∀ᵐx∂(volume:Measure Plane),μ i t x≠0→x∈Metric.ball (b i t) (2*r) := by
    filter_upwards [hs i] with x hx
    intro hn
    have hin : x∈Metric.closedBall (b i t) r := by_contra fun hout=>hn (hx hout)
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt (by linarith:r<2*r))
  have hso (i:ι) : ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (b i t) (2*r)→μ i t x=0 := by
    filter_upwards [hActive i] with x hx
    exact fun hout=>by_contra fun hn=>hout (hx hn)
  have hcoarse:=CorrectedEnergyStatic.support_common_origin (fun i=>μ i t) hso
  have hQ (i:ι) := CenteredLocalStreamC1.contDiffOn_stream (hI i) (by positivity:0<2*r) (hV i)
  have hQSpace (i:ι) (x:Plane) (hx:x∈Metric.ball (b i t) (2*r)) :
      DifferentiableAt ℝ (fun z=>Q i (t,z)) x :=
    (((hQ i).contDiffAt (((hI i).prod Metric.isOpen_ball).mem_nhds
      (show (t,x)∈I i ×ˢ Metric.ball (b i t) (2*r) from ⟨htI i,hx⟩))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hQStream (i:ι) (x:Plane) (hx:x∈Metric.ball (b i t) (2*r)) :
      perp (gradient (fun z=>Q i (t,z)) x)=V (t,x) :=
    AdaptedVelocityStream.perp_gradient_stream (V:=ClusterVarianceDynamics.exteriorField ε μ u t)
      (b:=b i t) (x:=x) (by positivity:0<2*r) (hSlice i t (htI i)) (hdiv i t (htI i)) hx
  have hExt:=LocalStreamExternalRateCancellation.externalRate_eq_sum ε μ u t h1 hTop hcoarse hu hspeed
    (fun i x=>Q i (t,x))
    (fun i=>(hActive i).mono fun x hx hn=>hQSpace i x (hx hn))
    (fun i=>(hActive i).mono fun x hx hn=>hQStream i x (hx hn))
  have hWork (i:ι) : (∫x:Plane,μ i t x*fderiv ℝ (fun z=>Q i (t,z)) x (u t x))=W i := by
    apply integral_congr_ae
    filter_upwards [hActive i] with x hx
    by_cases hz:μ i t x=0
    · simp only [hz,zero_mul]
    have hg : gradient (fun z=>Q i (t,z)) x=-perp (V (t,x)) := by
      rw [←hQStream i x (hx hz),perp_perp,neg_neg]
    rw [←inner_gradient_left,hg]
    simp only [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.neg_re,Complex.neg_im,perp_re,perp_im]
    ring
  have hExternal : LogEnergyCancellation.externalRate (total ε μ) u t=∑i,ε i*W i :=
    hExt.2.2.trans (Finset.sum_congr rfl fun i _=>congrArg (fun z:ℝ=>ε i*z) (hWork i))
  have hCenter (i:ι) : perp (gradient (fun z=>P (t,z)) (b i t))=V (t,b i t) :=
    hmatch i t (htI i) _ (Metric.mem_ball_self (by positivity))
  have hPoint:=PointKernelRateMatching.rate_zero_eq_full_point_and_base_work ε b P V t hCenter
  have hMoment (i:ι) := MatchingPotentialMomentRateC1.rate_eq_radial_work (μ i) u
    (hI i) (htI i) hr (hb i) (hTop i) (hmass i) (hs i) hu hspeed
    (hV i) (hSlice i) (hdiv i) (hP i) (fun p hp=>hmatch i p.1 hp.1 p.2 hp.2)
  have hRate (i:ι) : ParameterScalarTransport.rate
      (fun p:(ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1)
      (fun s=>(s,b i s)) (μ i) u t=T i+W i-inner ℝ (perp (deriv (b i) t)) (V (t,b i t)) := by
    rw [(hb i).deriv]
    exact (hMoment i).2.2
  have hfield (x:Plane) : u t x=canonicalVelocity (ClusterEnergy.vorticity ε (fun j=>μ j t)) x+
      ClusterVarianceDynamics.exteriorField ε μ u t x := by
    unfold ClusterVarianceDynamics.exteriorField ClusterVarianceDynamics.clusterVorticity
    abel
  have hsrc (i:ι) := CentroidDynamics.sourceRate_eq_centroidRate ε μ u
    (ClusterVarianceDynamics.exteriorField ε μ u) h1 hTop hmass hu hspeed hfield i
  have hdb (i:ι) : deriv (b i) t=PointEnergyVelocity.pointVelocity ε b P t i+
      CentroidDynamics.internalError ε μ i t+CenteredStreamRate.exteriorError (μ i t) V t := by
    rw [(hb i).deriv,←(hsrc i).2.2.2,CentroidDynamics.sourceRate,
      ←ClusterSourceEnergyRate.pointVelocity_eq ε μ u P t hCenter i]
    rfl
  have hPair (i:ι) : inner ℝ (perp (PointEnergyVelocity.pointVelocity ε b P t i)) (deriv (b i) t)=
      inner ℝ (perp (PointEnergyVelocity.pointVelocity ε b P t i)) (CentroidDynamics.internalError ε μ i t)+
      inner ℝ (perp (PointEnergyVelocity.pointVelocity ε b P t i)) (CenteredStreamRate.exteriorError (μ i t) V t) := by
    rw [hdb,inner_add_right,inner_add_right]
    have hz : inner ℝ (perp (PointEnergyVelocity.pointVelocity ε b P t i))
        (PointEnergyVelocity.pointVelocity ε b P t i)=0 := by
      rw [real_inner_comm]
      exact AdaptedRadius.inner_self_perp _
    rw [hz,zero_add]
  change LogEnergyCancellation.externalRate (total ε μ) u t-
    PointEnergyTransport.rate ε b (fun _=>0) t-
    (∑i,ε i*ParameterScalarTransport.rate
      (fun p:(ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1) (fun s=>(s,b i s)) (μ i) u t)=_
  rw [hExternal,hPoint]
  simp_rw [hRate,hPair,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  unfold radialSourceRate CenteredStreamRate.centeredRate
  change _=-(∑i,ε i*(T i+inner ℝ (perp (PointEnergyVelocity.pointVelocity ε b P t i))
    (CenteredStreamRate.exteriorError (μ i t) V t)))-
    ∑i,ε i*inner ℝ (perp (PointEnergyVelocity.pointVelocity ε b P t i)) (CentroidDynamics.internalError ε μ i t)
  simp only [mul_add,Finset.sum_add_distrib]
  ring

end EulerLean.Patch.ClusterSourceEnergyRateC1
