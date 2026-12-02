import EulerLean.Patch.UniformAdaptedBounds

/-!
# Actual quadratic bounds for centered stream remainders

Source: Section 7, equations (7.3)--(7.6). The constant and linear parts
are removed from the genuine scalar stream. Its actual spatial Hessian
bound yields a quadratic remainder and a linear first derivative, on the
same provided ball. The angular pairing has the corresponding quadratic
bound. No time derivative, material-stream Hessian, or concentration
estimate is assumed or inferred in this calculus lemma.
-/

noncomputable section

namespace EulerLean.Patch.CenteredStreamBounds

open Set Filter AdaptedRadius AdaptedDerivativeBounds UniformAdaptedBounds
open scoped Topology

theorem norm_second_centeredStream_le {P : Plane → ℝ} {b y : Plane}
    (hP : ContDiffAt ℝ 2 P (b + y)) :
    ‖secondDerivative (centeredStream P b) y‖ ≤ ‖secondDerivative P (b + y)‖ := by
  have heq : correction P b 0 1 0 = centeredStream P b := by
    funext z
    simp [correction, rotatedStream]
  have hp : ContDiffAt ℝ 2 P (b + rotation (Circle.exp 0) y) := by
    simpa using hP
  simpa [heq] using
    (norm_second_correction_le (θ := 0) (ε := 1) (Ω := 0) hp (by norm_num))

/-- Actual stream regularity and Hessian bounds on a provided ball yield
both centered estimates, including its center. -/
theorem centeredStream_bounds {P : Plane → ℝ} {b : Plane} {r B : ℝ}
    (hr : 0 < r)
    (hP : ∀ x : Plane, ‖x - b‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖secondDerivative P x‖ ≤ B) :
    ∀ y : Plane, ‖y‖ < r → |centeredStream P b y| ≤ B * ‖y‖ ^ 2 ∧
      ‖fderiv ℝ (centeredStream P b) y‖ ≤ B * ‖y‖ := by
  have hreg (y : Plane) (hy : ‖y‖ < 2 * r) : ContDiffAt ℝ 2 (centeredStream P b) y :=
    contDiffAt_centeredStream (hP (b + y) (by simpa only [add_sub_cancel_left] using hy))
  have hnorm (y : Plane) (hy : ‖y‖ < 2 * r) : ‖secondDerivative (centeredStream P b) y‖ ≤ B :=
    (norm_second_centeredStream_le (hP (b + y) (by simpa only [add_sub_cancel_left] using hy))).trans
      (hH (b + y) (by simpa only [add_sub_cancel_left] using hy))
  have hp0 := hP b (by simpa only [sub_self, norm_zero] using mul_pos (by norm_num : (0 : ℝ) < 2) hr)
  apply quadratic_of_uniform_hessian hr hreg hnorm
  · simp [centeredStream]
  · have hd := (hasFDerivAt_centeredStream (b := b) (h := 0)
      (by simpa only [add_zero] using hp0.differentiableAt (by norm_num))).fderiv
    simpa only [add_zero, sub_self] using hd

theorem angular_pairing_bound {P : Plane → ℝ} {b : Plane} {r B : ℝ}
    (hr : 0 < r)
    (hP : ∀ x : Plane, ‖x - b‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖secondDerivative P x‖ ≤ B)
    {y : Plane} (hy : ‖y‖ < r) :
    |fderiv ℝ (centeredStream P b) y (perp y)| ≤ B * ‖y‖ ^ 2 := by
  have hD := (centeredStream_bounds hr hP hH y hy).2
  calc
    _ = ‖fderiv ℝ (centeredStream P b) y (perp y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (centeredStream P b) y‖ * ‖perp y‖ :=
      (fderiv ℝ (centeredStream P b) y).le_opNorm _
    _ ≤ (B * ‖y‖) * ‖y‖ := by
      rw [show ‖perp y‖ = ‖y‖ by simp [perp]]
      exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ = _ := by ring

end EulerLean.Patch.CenteredStreamBounds
