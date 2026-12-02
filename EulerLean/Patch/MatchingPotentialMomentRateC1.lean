import EulerLean.Patch.MatchingPotentialDifferentialC1
import EulerLean.Patch.CenteredStreamRateC1
import EulerLean.Patch.ParameterScalarTransport
import Mathlib.MeasureTheory.Function.Holder

/-!
# Actual tested potential-difference rate with a genuine centroid jet

The original parameter is (physical time,actual raw centroid). Actual
spatial matching identifies its literal scalar differential with the
true radial difference BEFORE integration. Genuine C1 and a bounded,
measurable transporting velocity derive ALL tested integrabilities.
Only afterwards do actual unit mass and finite integral algebra yield
the original material rate. No prescribed-potential time jet, assigned
rate, moment law or energy cancellation is assumed. Source PDF p.76.
-/

noncomputable section
namespace EulerLean.Patch.MatchingPotentialMomentRateC1
open Set Filter MeasureTheory Euler TransportMoment AdaptedTimeDerivative
open scoped Topology ENNReal

theorem rate_eq_radial_work (μ : ℝ→Plane→ℝ) (u : ℝ→Plane→Plane)
    {t r U : ℝ} {c' : Plane} {I : Set ℝ} (hI : IsOpen I) (ht : t∈I) (hr : 0<r)
    (hcent : HasDerivAt (centroid μ) c' t)
    (hTop : MemLp (μ t) ⊤ volume) (hmass : (∫x:Plane,μ t x)=1)
    (hs : ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid μ t) r→μ t x=0)
    (hu : AEStronglyMeasurable (u t) volume) (hspeed : ∀x:Plane,‖u t x‖≤U)
    {V : ℝ×Plane→Plane}
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball (centroid μ t) (2*r)))
    (hSlice : ∀s∈I,ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (s,x)) (Metric.ball (centroid μ t) (2*r)))
    (hdiv : ∀s∈I,∀x∈Metric.ball (centroid μ t) (2*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (s,y)) x).toLinearMap=0)
    {P : ℝ×Plane→ℝ}
    (hP : ∀s∈I,DifferentiableOn ℝ (fun x=>P (s,x)) (Metric.ball (centroid μ t) (2*r)))
    (hmatch : ∀p∈I ×ˢ Metric.ball (centroid μ t) (2*r),StreamTestDerivatives.streamTest P p=V p) :
    let b:=centroid μ t
    let α:=fun s:ℝ=>(s,centroid μ s)
    let D:=fun p:(ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1
    let Q:=ParametricStreamFunction.stream V b
    Integrable (fun x:Plane=>μ t x*fderiv ℝ D (α t,x) (deriv α t,u t x)) volume ∧
      Integrable (fun x:Plane=>μ t x*inner ℝ (perp (u t x)) (V (t,x))) volume ∧
      ParameterScalarTransport.rate D α μ u t=
        (∫x:Plane,μ t x*CenteredStreamRate.timePartial Q t x)-CenteredStreamRate.timePartial Q t b+
          (∫x:Plane,μ t x*inner ℝ (perp (u t x)) (V (t,x)))-inner ℝ (perp c') (V (t,b)) := by
  let b:=centroid μ t
  let α:=fun s:ℝ=>(s,centroid μ s)
  let D:=fun p:(ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1
  let Q:=ParametricStreamFunction.stream V b
  have ha : HasDerivAt α (1,c') t := (hasDerivAt_id t).prodMk hcent
  have hQ:=CenteredLocalStreamC1.contDiffOn_stream hI (by positivity:0<2*r) hV
  have hStream (s:ℝ) (hs:s∈I) (x:Plane) (hx:x∈Metric.ball b (2*r)) :
      perp (gradient (fun y=>Q (s,y)) x)=V (s,x) :=
    AdaptedVelocityStream.perp_gradient_stream (V:=fun y=>V (s,y)) (b:=b) (x:=x)
      (by positivity:0<2*r) (hSlice s hs) (hdiv s hs) hx
  have hx2 (x:Plane) (hx:x∈Metric.closedBall b r) : x∈Metric.ball b (2*r) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith:r<2*r))
  have hμI : Integrable (μ t) volume := by
    simpa only [smul_eq_mul,mul_one] using CenteredDensityEstimate.integrable_weighted
      hTop hs (f:=fun _:Plane=>(1:ℝ)) continuousOn_const
  have hVI : Integrable (fun x:Plane=>μ t x • V (t,x)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs
      (hV.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx=>⟨ht,hx2 x hx⟩))
  have hup : AEStronglyMeasurable (fun x:Plane=>perp (u t x)) volume :=
    (show Continuous (perp:Plane→Plane) from continuous_const.mul continuous_id).comp_aestronglyMeasurable hu
  have hWork : Integrable (fun x:Plane=>μ t x*inner ℝ (perp (u t x)) (V (t,x))) volume := by
    have hi := (innerSL ℝ).integrable_of_bilin_of_bdd_left U hup
      (Eventually.of_forall fun x=>by rw [norm_perp];exact hspeed x) hVI
    apply hi.congr
    filter_upwards [] with x
    change inner ℝ (perp (u t x)) (μ t x • V (t,x))=_
    rw [inner_smul_right]
  have hFacts:=CenteredStreamRateC1.centeredRate_eq_remainder hI hr hTop hmass hs hQ
    hV.continuousOn hStream ht (0:Plane)
  have hTime:=hFacts.1
  have hb : b∈Metric.ball b (2*r) := Metric.mem_ball_self (by positivity)
  have hQB := (hQ.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds
    (show (t,b)∈I ×ˢ Metric.ball (centroid μ t) (2*r) from ⟨ht,hb⟩))).differentiableAt (by norm_num)
  have heq : (fun x:Plane=>μ t x*fderiv ℝ D (α t,x) (deriv α t,u t x))=ᵐ[volume]
      (fun x:Plane=>(μ t x*CenteredStreamRate.timePartial Q t x+
        μ t x*inner ℝ (perp (u t x)) (V (t,x)))-μ t x*materialScalar Q t c' b) := by
    filter_upwards [hs] with x hxs
    by_cases hx:x∈Metric.closedBall b r
    · have hqx := (hQ.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds
        (show (t,x)∈I ×ˢ Metric.ball (centroid μ t) (2*r) from ⟨ht,hx2 x hx⟩))).differentiableAt (by norm_num)
      change μ t x*fderiv ℝ (fun p:(ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1)
        ((t,b),x) (deriv α t,u t x)=_
      rw [ha.deriv,MatchingPotentialDifferentialC1.fderiv_difference_apply hI (by positivity:0<2*r)
        hV hSlice hdiv hP hmatch ht hb (hx2 x hx) c' (u t x),
        CenteredStreamRate.materialScalar_eq hqx (hStream t ht x (hx2 x hx)) (u t x)]
      ring
    · simp only [hxs hx,zero_mul,add_zero,sub_self]
  have hRows : Integrable (fun x:Plane=>μ t x*fderiv ℝ D (α t,x) (deriv α t,u t x)) volume :=
    ((hTime.add hWork).sub (hμI.mul_const _)).congr heq.symm
  refine ⟨hRows,hWork,?_⟩
  change (∫x:Plane,μ t x*fderiv ℝ D (α t,x) (deriv α t,u t x))=_
  have hsplit:=integral_sub (hTime.add hWork) (hμI.mul_const (materialScalar Q t c' b))
  change (∫x:Plane,(μ t x*CenteredStreamRate.timePartial Q t x+
    μ t x*inner ℝ (perp (u t x)) (V (t,x)))-μ t x*materialScalar Q t c' b)=
      (∫x:Plane,μ t x*CenteredStreamRate.timePartial Q t x+
        μ t x*inner ℝ (perp (u t x)) (V (t,x)))-
      (∫x:Plane,μ t x*materialScalar Q t c' b) at hsplit
  have hadd:=integral_add hTime hWork
  change (∫x:Plane,μ t x*CenteredStreamRate.timePartial Q t x+
    μ t x*inner ℝ (perp (u t x)) (V (t,x)))=
      (∫x:Plane,μ t x*CenteredStreamRate.timePartial Q t x)+
      (∫x:Plane,μ t x*inner ℝ (perp (u t x)) (V (t,x))) at hadd
  rw [integral_congr_ae heq,hsplit,hadd,integral_mul_const,hmass,one_mul,
    CenteredStreamRate.materialScalar_eq hQB (hStream t ht b hb) c']
  ring

end EulerLean.Patch.MatchingPotentialMomentRateC1
