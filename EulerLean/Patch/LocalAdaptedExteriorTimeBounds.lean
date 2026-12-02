import EulerLean.Patch.AdaptedExteriorTimeBounds
import EulerLean.Patch.LocalMaterialStreamHessian
import EulerLean.Patch.AdaptedVelocityStream

/-!
# Exterior temporal bounds on the actual supplied source neighborhood

Source: Lemma 3.2, page 24, and the temporal estimate after (7.6), page 78.
The field is smooth and divergence-free only on an open time product and
the fixed spatial ball. The actual radial stream supplies both the spatial
and material Hessians; no global extension constants enter the estimate.
Actual centroid and angle jets give its true time derivative. This does
not assume or prove concentration or the full adapted-moment inequality.
-/

noncomputable section

namespace EulerLean.Patch.LocalAdaptedExteriorTimeBounds

open Set Filter AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds
open MaterialStreamHessian AdaptedExteriorTimeBounds
open scoped Topology

theorem stream_correctionRate_bound {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b (2 * r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball b (2 * r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) {b' v : Plane} {θ ε Ω' θ' A B H E : ℝ}
    (hε : |ε| = 1) (hH0 : 0 ≤ H) (hE : ‖b' - v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖spatialJacobian V (t, x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖spatialHessian V (t, x)‖ ≤ H)
    {y : Plane} (hy : ‖y‖ < r) :
    |correctionRate (Euler.ParametricStreamFunction.stream V b) b θ ε Ω' θ' t b' y| ≤
      (B + E * H + |θ'| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  have h2r : 0 < 2 * r := by positivity
  have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Plane => V (t, x)) (Metric.ball b (2 * r)) :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hΨ (x : Plane) (hx : ‖x - b‖ < 2 * r) :=
    LocalStreamExtension.contDiffAt_stream hI h2r hV ht
      (show x ∈ Metric.ball b (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  apply correctionRate_bound hr hε
    (fun x hx => ((hΨ x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun x hx => ?_)
    (fun x hx => (LocalMaterialStreamHessian.contDiffAt_materialScalar hI h2r hV ht b'
      (show x ∈ Metric.ball b (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun x hx => ?_) hy
  · exact (AdaptedVelocityStream.norm_secondDerivative_stream h2r hslice (hdiv t ht)
      (show x ∈ Metric.ball b (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).le.trans (hA x hx)
  · exact (LocalMaterialStreamHessian.norm_hessian_material_stream_le_change_velocity hI h2r hV hdiv ht v b'
      (show x ∈ Metric.ball b (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
        (hB x hx) (hH x hx)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE hH0))

/-- Source angle θ'=Ω and the actual centroid/rotation derivatives imply
the actual temporal derivative on the supplied local tube product. The
stream base is fixed at the queried center for this local calculation. -/
theorem actual_stream_time_bound {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {c : ℝ → Plane} {θ Ω : ℝ → ℝ} {t Ω' ε r A B H E : ℝ}
    {b' v : Plane} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball (c t) (2 * r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (c t) (2 * r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s, x)).toLinearMap = 0)
    (ht : t ∈ I) (hc : HasDerivAt c b' t) (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hε : |ε| = 1) (hH0 : 0 ≤ H) (hE : ‖b' - v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x - c t‖ < 2 * r → ‖spatialJacobian V (t, x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x - c t‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x - c t‖ < 2 * r → ‖spatialHessian V (t, x)‖ ≤ H)
    {y : Plane} (hy : ‖y‖ < r) :
    HasDerivAt (fun s => timeCorrection (Euler.ParametricStreamFunction.stream V (c t)) c θ Ω ε s y)
      (correctionRate (Euler.ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y) t ∧
      |correctionRate (Euler.ParametricStreamFunction.stream V (c t)) (c t) (θ t) ε Ω' (Ω t) t b' y| ≤
        (B + E * H + |Ω t| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  have h2r : 0 < 2 * r := by positivity
  have hcenter : c t ∈ Metric.ball (c t) (2 * r) := Metric.mem_ball_self h2r
  have hfar : c t + rotation (Circle.exp (θ t)) y ∈ Metric.ball (c t) (2 * r) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    linarith
  exact ⟨hasDerivAt_timeCorrection_source_angle hc hθ hΩ
    ((LocalStreamExtension.contDiffAt_stream hI h2r hV ht hcenter).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    ((LocalStreamExtension.contDiffAt_stream hI h2r hV ht hfar).differentiableAt (by simp)),
    stream_correctionRate_bound hI hr hV hdiv ht hε hH0 hE hA hB hH hy⟩

end EulerLean.Patch.LocalAdaptedExteriorTimeBounds
