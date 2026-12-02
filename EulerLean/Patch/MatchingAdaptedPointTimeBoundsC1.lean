import EulerLean.Patch.MatchingAdaptedTimeBoundsC1

/-!
# Matching scalar time bounds retaining the source POINT-direction B

The actual material-Jacobian cap B is evaluated at the supplied frozen
point velocity v. The unchanged genuine C1 direction-change theorem and
ACTUAL spatial Hessian cap H give the center-direction cap B+E*H, where
E bounds the actual center-velocity defect. The existing matching-stream
producer then derives HasDerivAt of the SAME literal P correction, with
the rate expressed ONLY through the fixed-base radial primitive.

The entire source angular/Omega-prime/circulation expression is retained.
No Pe time jet, raw correctionRate(Pe) identity, centroid ODE or desired
source cost is assumed. This is the local exterior ingredient for source
PDFp78 and the point-direction B convention of source Lemma3.2.
-/

noncomputable section
namespace EulerLean.Patch.MatchingAdaptedPointTimeBoundsC1
open Set Filter Euler AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian
open scoped Topology

theorem actual_time_bound {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {c : ℝ → Plane} {θ Ω : ℝ → ℝ} {t Ω' ε r A B H E : ℝ}
    {b' v : Plane} (hr : 0 < r)
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball (c t) (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball (c t) (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s,x)) (Metric.ball (c t) (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (c t) (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap = 0)
    {P : SpaceTime → ℝ}
    (hP : ∀ s ∈ I, DifferentiableOn ℝ (fun x => P (s,x)) (Metric.ball (c t) (2*r)))
    (hmatch : ∀ p ∈ I ×ˢ Metric.ball (c t) (2*r), StreamTestDerivatives.streamTest P p = V p)
    (ht : t ∈ I) (hc : HasDerivAt c b' t) (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hε : |ε| = 1) (hH0 : 0 ≤ H) (hE : ‖b'-v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖spatialJacobian V (t,x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖materialJacobian V v (t,x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x-c t‖ < 2*r → ‖spatialHessian V (t,x)‖ ≤ H)
    {y : Plane} (hy : ‖y‖ < r) :
    HasDerivAt (fun s => timeCorrection P c θ Ω ε s y)
      (correctionRate (ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y) t ∧
      |correctionRate (ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y| ≤
        (B + E*H + |Ω t| * A + |Ω'| / 2) * ‖y‖^2 := by
  have ho : IsOpen (I ×ˢ Metric.ball (c t) (2*r)) := hI.prod Metric.isOpen_ball
  have hCentroid (x : Plane) (hx : ‖x-c t‖ < 2*r) :
      ‖materialJacobian V b' (t,x)‖ ≤ B+E*H := by
    have hxBall : x ∈ Metric.ball (c t) (2*r) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hSub := (LocalAdaptedExteriorTimeBoundsC1.norm_materialJacobian_sub_le ho hG
      (show (t,x) ∈ I ×ˢ Metric.ball (c t) (2*r) from ⟨ht,hxBall⟩) v b').trans
        (mul_le_mul_of_nonneg_right (hH x hx) (norm_nonneg _))
    calc
      _ ≤ ‖materialJacobian V b' (t,x)-materialJacobian V v (t,x)‖ +
          ‖materialJacobian V v (t,x)‖ := norm_le_norm_sub_add _ _
      _ ≤ H*‖b'-v‖+B := add_le_add hSub (hB x hx)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hE hH0]
  exact MatchingAdaptedTimeBoundsC1.actual_time_bound hI hr hV hG hSlice hdiv hP hmatch
    ht hc hθ hΩ hε hA hCentroid hy

end EulerLean.Patch.MatchingAdaptedPointTimeBoundsC1
