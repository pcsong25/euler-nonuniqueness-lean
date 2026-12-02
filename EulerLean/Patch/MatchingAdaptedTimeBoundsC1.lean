import EulerLean.Patch.LocalAdaptedExteriorTimeBoundsC1
import EulerLean.Patch.CenteredStreamMatching

/-!
# True matching-stream time derivative with the actual frozen center direction

Source PDF p.78 after (7.6). Actual V and its ACTUAL spatial Jacobian are
C1 on one open time cylinder and the SAME doubled ball; spatial slices
are smooth and divergence free. The actual radial stream's material
scalar is genuinely spatial C2, and its Hessian norm equals the material
Jacobian in the FROZEN spatial direction b'. The unchanged quadratic
Taylor theorem therefore gives B+|theta-prime|A+|Omega-prime|/2 directly.

For the SAME prescribed P, only spatial differentiability and actual
J-gradient matching are required. Original center/angle jets give true
near-time containment of both queried locations. The proved centered
matching identity equates the LITERAL P correction with the radial one
on that neighborhood BEFORE HasDerivAt is transferred. Its rate is
expressed using the fixed-base radial primitive, never raw time jets of P.
The full circulation divisor, angular sign and Omega-prime term remain.
No derivative of a time gauge, direction-replacement error, higher time
regularity, endpoint jet or complete source budget is asserted.
-/

noncomputable section
namespace EulerLean.Patch.MatchingAdaptedTimeBoundsC1
open Set Filter Euler AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds
open MaterialStreamHessian AdaptedExteriorTimeBounds
open scoped Topology

theorem radial_correctionRate_bound {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball b (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s,x)) (Metric.ball b (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball b (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) {b' : Plane} {θ ε Ω' θ' A B : ℝ}
    (hε : |ε| = 1)
    (hA : ∀ x : Plane, ‖x-b‖ < 2*r → ‖spatialJacobian V (t,x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x-b‖ < 2*r → ‖materialJacobian V b' (t,x)‖ ≤ B)
    {y : Plane} (hy : ‖y‖ < r) :
    |correctionRate (ParametricStreamFunction.stream V b) b θ ε Ω' θ' t b' y| ≤
      (B + |θ'| * A + |Ω'| / 2) * ‖y‖^2 := by
  have h2r : 0 < 2*r := by positivity
  have hΨ := LocalStreamFunction.contDiffOn_stream h2r (hSlice t ht) (hdiv t ht)
  have hM := MaterialStreamHessianC1.contDiffOn_material_radial_scalar hI h2r hV hG hSlice hdiv ht b'
  apply correctionRate_bound hr hε
    (fun x hx => (hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds
      (show x ∈ Metric.ball b (2*r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun x hx => ?_)
    (fun x hx => hM.contDiffAt (Metric.isOpen_ball.mem_nhds
      (show x ∈ Metric.ball b (2*r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)))
    (fun x hx => ?_) hy
  · exact (AdaptedVelocityStream.norm_secondDerivative_stream h2r (hSlice t ht) (hdiv t ht)
      (show x ∈ Metric.ball b (2*r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).le.trans (hA x hx)
  · have hxBall : x ∈ Metric.ball b (2*r) := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hNorm := MaterialStreamHessianC1.norm_hessian_radial_stream hI h2r hV hG hSlice hdiv
      (show (t,x) ∈ I ×ˢ Metric.ball b (2*r) from ⟨ht, hxBall⟩) b'
    change ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t b')) x‖ ≤ _
    rw [hNorm]
    exact hB x hx

theorem actual_time_bound {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {c : ℝ → Plane} {θ Ω : ℝ → ℝ} {t Ω' ε r A B : ℝ}
    {b' : Plane} (hr : 0 < r)
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball (c t) (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball (c t) (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s,x)) (Metric.ball (c t) (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (c t) (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap = 0)
    {P : SpaceTime → ℝ}
    (hP : ∀ s ∈ I, DifferentiableOn ℝ (fun x => P (s,x)) (Metric.ball (c t) (2*r)))
    (hmatch : ∀ p ∈ I ×ˢ Metric.ball (c t) (2*r), StreamTestDerivatives.streamTest P p = V p)
    (ht : t ∈ I) (hc : HasDerivAt c b' t) (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hε : |ε| = 1)
    (hA : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖spatialJacobian V (t,x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖materialJacobian V b' (t,x)‖ ≤ B)
    {y : Plane} (hy : ‖y‖ < r) :
    HasDerivAt (fun s => timeCorrection P c θ Ω ε s y)
      (correctionRate (ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y) t ∧
      |correctionRate (ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y| ≤
        (B + |Ω t| * A + |Ω'| / 2) * ‖y‖^2 := by
  have h2r : 0 < 2*r := by positivity
  have ho : IsOpen (I ×ˢ Metric.ball (c t) (2*r)) := hI.prod Metric.isOpen_ball
  have hΨ := CenteredLocalStreamC1.contDiffOn_stream hI h2r hV
  have hStream := (LocalStreamSpatialContinuity.spatial_properties h2r hSlice hdiv).2
  have hD : ContDiffOn ℝ 1 (Dx (ParametricStreamFunction.stream V (c t)))
      (I ×ˢ Metric.ball (c t) (2*r)) :=
    (LocalStreamFunction.formMap.contDiff.comp_contDiffOn hV).congr
      (fun p hp => (hStream p hp).1)
  have hcenter : (t,c t) ∈ I ×ˢ Metric.ball (c t) (2*r) := ⟨ht, Metric.mem_ball_self h2r⟩
  have hfar : (t,c t+rotation (Circle.exp (θ t)) y) ∈ I ×ˢ Metric.ball (c t) (2*r) := by
    refine ⟨ht, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    linarith
  have hd := AdaptedTimeDerivativeC1.hasDerivAt_timeCorrection_source_angle (ε := ε) ho hΨ hD
    hc hθ hΩ hcenter hfar
  have hNearCenter : ∀ᶠ s in 𝓝 t, c s ∈ Metric.ball (c t) (2*r) :=
    hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hcenter.2)
  have hNearFar : ∀ᶠ s in 𝓝 t,
      c s+rotation (Circle.exp (θ s)) y ∈ Metric.ball (c t) (2*r) :=
    (hc.continuousAt.add (hasDerivAt_rotation hθ y).continuousAt).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hfar.2)
  have he : (fun s => timeCorrection P c θ Ω ε s y) =ᶠ[𝓝 t]
      (fun s => timeCorrection (ParametricStreamFunction.stream V (c t)) c θ Ω ε s y) := by
    filter_upwards [hI.mem_nhds ht, hNearCenter, hNearFar] with s hs hcs hfs
    have hEq := CenteredStreamMatching.centered_eq_of_perp_gradient_eq Metric.isOpen_ball
      (convex_ball (c t) (2*r)).isPreconnected (hP s hs)
      ((LocalStreamFunction.contDiffOn_stream h2r (hSlice s hs) (hdiv s hs)).differentiableOn (by simp))
      (fun z hz => (hmatch (s,z) ⟨hs,hz⟩).trans
        (AdaptedVelocityStream.perp_gradient_stream h2r (hSlice s hs) (hdiv s hs) hz).symm)
      hcs hfs
    unfold timeCorrection correction rotatedStream
    rw [hEq]
    rfl
  exact ⟨hd.congr_of_eventuallyEq he, radial_correctionRate_bound hI hr hV hG hSlice hdiv ht hε hA hB hy⟩

end EulerLean.Patch.MatchingAdaptedTimeBoundsC1
