import EulerLean.Patch.AdaptedExteriorTimeBounds
import EulerLean.Patch.MaterialStreamHessianC1
import EulerLean.Patch.AdaptedVelocityStream
import EulerLean.Patch.AdaptedTimeDerivativeC1

/-!
# Actual local exterior time bounds under first-order time regularity

The original velocity and its ACTUAL spatial Jacobian are jointly C1 on
an open time product and the SAME spatial ball; only spatial slices are
smooth. Restricting the true joint derivative of that Jacobian to space
identifies its actual spatial Hessian. Changing the frozen material
direction therefore has EXACTLY the Hessian error, without a time-infinity
or supplied mixed-jet hypothesis.

The genuine material-stream Hessian norm and DERIVED spatial C2 regularity
feed the UNCHANGED generic quadratic Taylor estimate. Original centroid,
angle and rotation jets give the true temporal derivative with source
angle theta-prime=Omega. Full circulation division, angular signs and the
Omega-prime/2 term are preserved. Source PDF pp.24,77--78, after (7.6).
No concentration, stopped regime, RLF, material-bound producer, temporal
Lipschitz estimate or joint time-infinity conclusion is assumed or proved.
-/

noncomputable section
namespace EulerLean.Patch.LocalAdaptedExteriorTimeBoundsC1
open Set Filter AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds
open MaterialStreamHessian AdaptedExteriorTimeBounds
open scoped Topology

theorem spatialHessian_eq {S : Set SpaceTime} (hS : IsOpen S)
    {V : SpaceTime → Plane} (hG : ContDiffOn ℝ 1 (spatialJacobian V) S)
    {p : SpaceTime} (hp : p ∈ S) :
    spatialHessian V p=(fderiv ℝ (spatialJacobian V) p).comp spatialInjection := by
  have hd := ((hG.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hinj : HasFDerivAt (𝕜 := ℝ) (fun y : Plane => (p.1,y)) spatialInjection p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hd.comp p.2 hinj).fderiv

theorem materialJacobian_sub {S : Set SpaceTime} (hS : IsOpen S)
    {V : SpaceTime → Plane} (hG : ContDiffOn ℝ 1 (spatialJacobian V) S)
    {p : SpaceTime} (hp : p ∈ S) (v b' : Plane) :
    materialJacobian V b' p-materialJacobian V v p=spatialHessian V p (b'-v) := by
  unfold materialJacobian
  rw [←map_sub]
  have he : ((1,b') : SpaceTime)-(1,v)=spatialInjection (b'-v) := by ext <;> simp
  rw [he,spatialHessian_eq hS hG hp]
  rfl

theorem norm_materialJacobian_sub_le {S : Set SpaceTime} (hS : IsOpen S)
    {V : SpaceTime → Plane} (hG : ContDiffOn ℝ 1 (spatialJacobian V) S)
    {p : SpaceTime} (hp : p ∈ S) (v b' : Plane) :
    ‖materialJacobian V b' p-materialJacobian V v p‖ ≤ ‖spatialHessian V p‖*‖b'-v‖ := by
  rw [materialJacobian_sub hS hG hp]
  exact (spatialHessian V p).le_opNorm (b'-v)

theorem stream_correctionRate_bound {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball b (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s,x)) (Metric.ball b (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball b (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap=0)
    {t : ℝ} (ht : t ∈ I) {b' v : Plane} {θ ε Ω' θ' A B H E : ℝ}
    (hε : |ε|=1) (hH0 : 0 ≤ H) (hE : ‖b'-v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x-b‖ < 2*r → ‖spatialJacobian V (t,x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x-b‖ < 2*r → ‖materialJacobian V v (t,x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x-b‖ < 2*r → ‖spatialHessian V (t,x)‖ ≤ H)
    {y : Plane} (hy : ‖y‖ < r) :
    |correctionRate (Euler.ParametricStreamFunction.stream V b) b θ ε Ω' θ' t b' y| ≤
      (B+E*H+|θ'| *A+|Ω'| /2)*‖y‖^2 := by
  have h2r : 0 < 2*r := by positivity
  have ho : IsOpen (I ×ˢ Metric.ball b (2*r)) := hI.prod Metric.isOpen_ball
  have hΨ := Euler.LocalStreamFunction.contDiffOn_stream h2r (hSlice t ht) (hdiv t ht)
  have hM := MaterialStreamHessianC1.contDiffOn_material_radial_scalar hI h2r hV hG hSlice hdiv ht b'
  apply correctionRate_bound hr hε
    (fun x hx => (hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds
      (show x ∈ Metric.ball b (2*r) by simpa only [Metric.mem_ball,dist_eq_norm] using hx))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun x hx => ?_)
    (fun x hx => hM.contDiffAt (Metric.isOpen_ball.mem_nhds
      (show x ∈ Metric.ball b (2*r) by simpa only [Metric.mem_ball,dist_eq_norm] using hx)))
    (fun x hx => ?_) hy
  · exact (AdaptedVelocityStream.norm_secondDerivative_stream h2r (hSlice t ht) (hdiv t ht)
      (show x ∈ Metric.ball b (2*r) by simpa only [Metric.mem_ball,dist_eq_norm] using hx)).le.trans (hA x hx)
  · have hxBall : x ∈ Metric.ball b (2*r) := by simpa only [Metric.mem_ball,dist_eq_norm] using hx
    have hNorm := MaterialStreamHessianC1.norm_hessian_radial_stream hI h2r hV hG hSlice hdiv
      (show (t,x) ∈ I ×ˢ Metric.ball b (2*r) from ⟨ht,hxBall⟩) b'
    change ‖fderiv ℝ (fderiv ℝ (materialScalar (Euler.ParametricStreamFunction.stream V b) t b')) x‖ ≤ _
    rw [hNorm]
    have hSub := (norm_materialJacobian_sub_le ho hG (show (t,x) ∈ I ×ˢ Metric.ball b (2*r) from
      ⟨ht,hxBall⟩) v b').trans (mul_le_mul_of_nonneg_right (hH x hx) (norm_nonneg _))
    calc
      ‖materialJacobian V b' (t,x)‖ ≤
          ‖materialJacobian V b' (t,x)-materialJacobian V v (t,x)‖+‖materialJacobian V v (t,x)‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ H*‖b'-v‖+B := add_le_add hSub (hB x hx)
      _ ≤ B+E*H := by nlinarith [mul_le_mul_of_nonneg_right hE hH0]

/-- The source angle and genuine original center/rotation jets give the actual rate. -/
theorem actual_stream_time_bound {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {c : ℝ → Plane} {θ Ω : ℝ → ℝ} {t Ω' ε r A B H E : ℝ}
    {b' v : Plane} (hr : 0 < r)
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball (c t) (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball (c t) (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s,x)) (Metric.ball (c t) (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (c t) (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap=0)
    (ht : t ∈ I) (hc : HasDerivAt c b' t) (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hε : |ε|=1) (hH0 : 0 ≤ H) (hE : ‖b'-v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖spatialJacobian V (t,x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖materialJacobian V v (t,x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖spatialHessian V (t,x)‖ ≤ H)
    {y : Plane} (hy : ‖y‖ < r) :
    HasDerivAt (fun s => timeCorrection (Euler.ParametricStreamFunction.stream V (c t)) c θ Ω ε s y)
      (correctionRate (Euler.ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y) t ∧
      |correctionRate (Euler.ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y| ≤
        (B+E*H+|Ω t| *A+|Ω'| /2)*‖y‖^2 := by
  have h2r : 0 < 2*r := by positivity
  have ho : IsOpen (I ×ˢ Metric.ball (c t) (2*r)) := hI.prod Metric.isOpen_ball
  have hΨ := CenteredLocalStreamC1.contDiffOn_stream hI h2r hV
  have hStream := (LocalStreamSpatialContinuity.spatial_properties h2r hSlice hdiv).2
  have hD : ContDiffOn ℝ 1 (Dx (Euler.ParametricStreamFunction.stream V (c t)))
      (I ×ˢ Metric.ball (c t) (2*r)) :=
    (Euler.LocalStreamFunction.formMap.contDiff.comp_contDiffOn hV).congr
      (fun p hp => (hStream p hp).1)
  have hcenter : (t,c t) ∈ I ×ˢ Metric.ball (c t) (2*r) := ⟨ht,Metric.mem_ball_self h2r⟩
  have hfar : (t,c t+rotation (Circle.exp (θ t)) y) ∈ I ×ˢ Metric.ball (c t) (2*r) := by
    refine ⟨ht,?_⟩
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,LinearIsometryEquiv.norm_map]
    linarith
  exact ⟨AdaptedTimeDerivativeC1.hasDerivAt_timeCorrection_source_angle ho hΨ hD
    hc hθ hΩ hcenter hfar,
    stream_correctionRate_bound hI hr hV hG hSlice hdiv ht hε hH0 hE hA hB hH hy⟩

end EulerLean.Patch.LocalAdaptedExteriorTimeBoundsC1
