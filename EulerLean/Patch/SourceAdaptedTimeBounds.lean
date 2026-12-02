import EulerLean.Patch.AdaptedTotalTimeBounds
import EulerLean.Patch.LocalAdaptedExteriorTimeBounds

/-!
# Actual local point/exterior time differentiation in the source frame

Source: the temporal estimate following (7.6), page 78. The exterior stream
is constructed from the actual field on the provided open tube product.
Its spatial and frozen-material Hessians are derived, then combined with
the actual moving logarithmic point interactions. Rigid rotation cancels
from those interactions, while the exterior angular and Omega-prime terms
retain their source signs and fixed-circulation normalization.

This supplies the quantitative temporal correction from actual centroid
jets and velocity-error bounds. The concentration argument must still prove
the required small centroid errors and integrate the full source K0 cost.
-/

noncomputable section

namespace EulerLean.Patch.SourceAdaptedTimeBounds

open Set Filter AdaptedRadius AdaptedTimeDerivative AdaptedInteractionTimeBounds
open AdaptedDerivativeBounds MaterialStreamHessian AdaptedTotalTimeBounds
open scoped Topology

theorem actual_total_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I)
    {ε : ι → ℝ} {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    {t Ω' ell r W₀ D₀ A B H E : ℝ} {c c' v : Plane} {W δ : ι → Plane} {y : Plane} (i : ι)
    (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 2)
    (hW₀ : 0 ≤ W₀) (hD₀ : 0 ≤ D₀) (hH0 : 0 ≤ H)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hb : ∀ j, HasDerivAt (b j) (c' + Ω t • perp (b j t - c) + W j + δ j) t)
    (hε : ∀ j, |ε j| = 1) (hsep : ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    (hW : ∀ j, ‖W j‖ ≤ W₀) (hδ : ∀ j, ‖δ j‖ ≤ D₀)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball (b i t) (2 * r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (b i t) (2 * r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s, x)).toLinearMap = 0)
    (ht : t ∈ I)
    (hE : ‖c' + Ω t • perp (b i t - c) + W i + δ i - v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ‖spatialJacobian V (t, x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ‖spatialHessian V (t, x)‖ ≤ H)
    (hy : ‖y‖ < r) :
    let P := Euler.ParametricStreamFunction.stream V (b i t)
    HasDerivAt (fun s => totalCorrection ε b θ Ω P i s y)
      (clusterRate ε b θ i t W δ y +
        correctionRate P (b i t) (θ t) (ε i) Ω' (Ω t) t
          (c' + Ω t • perp (b i t - c) + W i + δ i) y) t ∧
      |clusterRate ε b θ i t W δ y +
        correctionRate P (b i t) (θ t) (ε i) Ω' (Ω t) t
          (c' + Ω t • perp (b i t - c) + W i + δ i) y| ≤
        ((4 * Fintype.card ι / ell ^ 3) * (W₀ + D₀) + B + E * H + |Ω t| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  let P := Euler.ParametricStreamFunction.stream V (b i t)
  let bi' := c' + Ω t • perp (b i t - c) + W i + δ i
  have h2r : 0 < 2 * r := by positivity
  have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Plane => V (t, x)) (Metric.ball (b i t) (2 * r)) :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hΨ (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ (⊤ : ℕ∞) P (t, x) :=
    LocalStreamExtension.contDiffAt_stream hI h2r hV ht
      (show x ∈ Metric.ball (b i t) (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  have hp (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (fun z => P (t, z)) x :=
    ((hΨ x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hpH (x : Plane) (hx : ‖x - b i t‖ < 2 * r) :
      ‖secondDerivative (fun z => P (t, z)) x‖ ≤ A :=
    (AdaptedVelocityStream.norm_secondDerivative_stream h2r hslice (hdiv t ht)
      (show x ∈ Metric.ball (b i t) (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).le.trans (hA x hx)
  have hm (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (materialScalar P t bi') x :=
    (LocalMaterialStreamHessian.contDiffAt_materialScalar hI h2r hV ht bi'
      (show x ∈ Metric.ball (b i t) (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hmH (x : Plane) (hx : ‖x - b i t‖ < 2 * r) :
      ‖secondDerivative (materialScalar P t bi') x‖ ≤ B + E * H :=
    (LocalMaterialStreamHessian.norm_hessian_material_stream_le_change_velocity hI h2r hV hdiv ht v bi'
      (show x ∈ Metric.ball (b i t) (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
        (hB x hx) (hH x hx)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE hH0))
  have hcenter : ‖b i t - b i t‖ < 2 * r := by simpa only [sub_self, norm_zero] using h2r
  have hfar : ‖b i t + rotation (Circle.exp (θ t)) y - b i t‖ < 2 * r := by
    rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    linarith
  simpa only [add_assoc] using AdaptedTotalTimeBounds.actual_total_time_bound i hell hr hrl hW₀ hD₀ hθ hΩ hb hε hsep hW hδ
    ((hΨ _ hcenter).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    ((hΨ _ hfar).differentiableAt (by simp)) hp hpH hm hmH hy

end EulerLean.Patch.SourceAdaptedTimeBounds
