import EulerLean.Euler.LocalStreamFunction
import EulerLean.Patch.UniformAdaptedBounds

/-!
# The source adapted stream constructed from an actual exterior velocity

The exterior stream is the explicit radial integral from
`Euler.LocalStreamFunction`. Its real C∞ regularity, velocity reconstruction
and exact Hessian norm are derived from smoothness and trace zero of the
actual exterior velocity on the fixed source ball. The point-kernel sum and
its centered rotating field are identified with the existing source stream,
so tangency of the adapted powers is a proved derivative identity, including
at the center. The final uniform spatial bounds replace the exterior-stream
hypotheses of (7.6), PDFp78, by actual exterior-velocity hypotheses.

This file asserts no time-variation estimate, material-moment estimate or
construction of the exterior velocity itself.
-/

noncomputable section

namespace EulerLean.Patch.AdaptedVelocityStream

open Set Filter AdaptedRadius AdaptedDerivativeBounds
open scoped Topology

local notation "stream" => Euler.LocalStreamFunction.stream

theorem hasFDerivAt_velocity {V : Plane → Plane} {b z : Plane} {r : ℝ}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r)) (hz : z ∈ Metric.ball b r) :
    HasFDerivAt V (fderiv ℝ V z) z :=
  ((hV.differentiableOn (by simp)) z hz).differentiableAt
    (Metric.isOpen_ball.mem_nhds hz) |>.hasFDerivAt

theorem contDiffAt_stream {V : Plane → Plane} {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) : ContDiffAt ℝ (⊤ : ℕ∞) (stream V b) x :=
  (Euler.LocalStreamFunction.contDiffOn_stream hr hV hdiv).contDiffAt
    (Metric.isOpen_ball.mem_nhds hx)

theorem perp_gradient_stream {V : Plane → Plane} {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) : perp (gradient (stream V b) x) = V x :=
  Euler.LocalStreamFunction.perp_gradient_stream hr (fun _ hz => hasFDerivAt_velocity hV hz) hdiv hx

/-- The Hessian input of the uniform adapted estimates is exactly the
actual velocity derivative norm, with no loss and including the center. -/
theorem norm_secondDerivative_stream {V : Plane → Plane} {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) :
    ‖secondDerivative (stream V b) x‖ = ‖fderiv ℝ V x‖ :=
  Euler.LocalStreamFunction.norm_hessian_stream hr (fun _ hz => hasFDerivAt_velocity hV hz) hdiv hx

/-- These are the genuine C² and Hessian hypotheses used in (7.6), now
discharged by actual smooth, divergence-free exterior-velocity data. -/
theorem stream_bounds {V : Plane → Plane} {b : Plane} {r A0 : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b (2 * r)))
    (hdiv : ∀ z ∈ Metric.ball b (2 * r), LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hDV : ∀ z ∈ Metric.ball b (2 * r), ‖fderiv ℝ V z‖ ≤ A0) :
    ∀ x : Plane, ‖x - b‖ < 2 * r →
      ContDiffAt ℝ 2 (stream V b) x ∧ ‖secondDerivative (stream V b) x‖ ≤ A0 := by
  intro x hx
  have hxb : x ∈ Metric.ball b (2 * r) := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have h2r : 0 < 2 * r := by positivity
  exact ⟨(contDiffAt_stream h2r hV hdiv hxb).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)),
    (norm_secondDerivative_stream h2r hV hdiv hxb).le.trans (hDV x hxb)⟩

/-- The regular point/exterior velocity expressed directly in physical
velocities, without an assumed scalar stream. -/
def pointVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (V : Plane → Plane) (x : Plane) : Plane :=
  (∑ j ∈ Finset.univ.erase i, strength j • kernel (x - centers j)) + V x

/-- The actual frozen field subtracts the actual center velocity before
the inverse rotation and the rotating-frame term. -/
def frozenVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (V : Plane → Plane)
    (θ ε Ω : ℝ) (y : Plane) : Plane :=
  ε • kernel y + (rotation (Circle.exp θ)).symm
    (pointVelocity strength centers i V (centers i + rotation (Circle.exp θ) y) -
      pointVelocity strength centers i V (centers i)) - Ω • perp y

theorem regularPointVelocity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι)
    {V : Plane → Plane} {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) :
    regularPointVelocity strength centers i (stream V b) x = pointVelocity strength centers i V x := by
  unfold regularPointVelocity pointVelocity
  rw [perp_gradient_stream hr hV hdiv hx]

theorem perp_gradient_regularPointStream_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι)
    {V : Plane → Plane} {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) (hsep : ∀ j, j ≠ i → x ≠ centers j) :
    perp (gradient (regularPointStream strength centers i (stream V b)) x) =
      pointVelocity strength centers i V x :=
  (perp_gradient_regularPointStream strength centers i hsep
    ((contDiffAt_stream hr hV hdiv hx).differentiableAt (by simp))).trans
      (regularPointVelocity_eq strength centers i hr hV hdiv hx)

theorem actualFrozenField_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι)
    {V : Plane → Plane} {r θ ε Ω : ℝ} {y : Plane} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball (centers i) r))
    (hdiv : ∀ z ∈ Metric.ball (centers i) r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hy : ‖y‖ < r) :
    actualFrozenField strength centers i (stream V (centers i)) θ ε Ω y =
      frozenVelocity strength centers i V θ ε Ω y := by
  have hxy : centers i + rotation (Circle.exp θ) y ∈ Metric.ball (centers i) r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map] using hy
  unfold actualFrozenField frozenVelocity
  rw [regularPointVelocity_eq strength centers i hr hV hdiv hxy,
    regularPointVelocity_eq strength centers i hr hV hdiv (Metric.mem_ball_self hr)]

/-- Genuine tangency for the actual exterior velocity and actual point
kernel sum. The source strength also appears in the stream denominator. -/
theorem source_adaptedPower_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι)
    {V : Plane → Plane} {r θ Ω : ℝ} {y : Plane} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball (centers i) r))
    (hdiv : ∀ z ∈ Metric.ball (centers i) r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hy : ‖y‖ < r) (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hsep_y : ∀ j, j ≠ i → centers i + rotation (Circle.exp θ) y ≠ centers j)
    (hε : strength i ≠ 0) (k : ℕ) :
    fderiv ℝ (adaptedPower (regularPointStream strength centers i (stream V (centers i)))
      (centers i) θ (strength i) Ω k) y (frozenVelocity strength centers i V θ (strength i) Ω y) = 0 := by
  rw [← actualFrozenField_eq strength centers i hr hV hdiv hy]
  have hxy : centers i + rotation (Circle.exp θ) y ∈ Metric.ball (centers i) r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map] using hy
  exact AdaptedRadius.source_adaptedPower_tangent strength centers i hsep hsep_y
    ((contDiffAt_stream hr hV hdiv (Metric.mem_ball_self hr)).differentiableAt (by simp))
    (contDiffAt_stream hr hV hdiv hxy) hε k

/-- The actual source separation and fixed tube discharge every pole-
avoidance condition of tangency; no scalar-stream or tangency hypothesis
is supplied. This includes y=0. -/
theorem source_adaptedPower_tangent_of_separation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι)
    {V : Plane → Plane} {ell r θ Ω : ℝ} {y : Plane}
    (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖centers i - centers j‖)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball (centers i) (2 * r)))
    (hdiv : ∀ z ∈ Metric.ball (centers i) (2 * r),
      LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0)
    (hy : ‖y‖ < r) (hε : strength i ≠ 0) (k : ℕ) :
    fderiv ℝ (adaptedPower (regularPointStream strength centers i (stream V (centers i)))
      (centers i) θ (strength i) Ω k) y (frozenVelocity strength centers i V θ (strength i) Ω y) = 0 := by
  have hsep0 (j : ι) (hj : j ≠ i) : centers i ≠ centers j :=
    sub_ne_zero.mp (norm_pos_iff.mp (hell.trans_le (hsep j hj)))
  have hsepy (j : ι) (hj : j ≠ i) : centers i + rotation (Circle.exp θ) y ≠ centers j := by
    intro heq
    have hn : ‖centers i - centers j‖ = ‖y‖ := by
      rw [← heq]
      simp only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, LinearIsometryEquiv.norm_map]
    have hjnorm := hsep j hj
    rw [hn] at hjnorm
    linarith
  exact source_adaptedPower_tangent strength centers i (by positivity) hV hdiv
    (by linarith : ‖y‖ < 2 * r) hsep0 hsepy hε k

/-- One radius and constants are chosen before every actual exterior
velocity, cluster, sign and phase. All scalar-stream assumptions in the
source uniform spatial estimates are proved from V, trace DV and ‖DV‖.
The allowed fixed tube radius is part of the data as in Lemma3.2. -/
theorem source_uniform_spatial_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) {k : ℕ} (hk : 2 ≤ k) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C ≥ 1, ∃ D ≥ 1,
      ∀ (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (V : Plane → Plane) (θ Ω : ℝ),
        (∀ j, |strength j| = 1) →
        (∀ j, j ≠ i → ell ≤ ‖centers i - centers j‖) →
        ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball (centers i) (2 * r)) →
        (∀ z ∈ Metric.ball (centers i) (2 * r),
          LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0) →
        (∀ z ∈ Metric.ball (centers i) (2 * r), ‖fderiv ℝ V z‖ ≤ A0) → |Ω| ≤ Ω0 →
        ∀ y : Plane, ‖y‖ < R →
          let P := regularPointStream strength centers i (stream V (centers i))
          let q := correction P (centers i) θ (strength i) Ω
          |q y| ≤ C * ‖y‖ ^ 2 ∧ ‖fderiv ℝ q y‖ ≤ C * ‖y‖ ∧ ‖secondDerivative q y‖ ≤ C ∧
          Real.exp (-1) * ‖y‖ ≤ radius P (centers i) θ (strength i) Ω y ∧
          radius P (centers i) θ (strength i) Ω y ≤ Real.exp 1 * ‖y‖ ∧
          ‖fderiv ℝ (actualMomentCorrection P (centers i) θ (strength i) Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k + 1) ∧
          ‖iteratedFDeriv ℝ 2 (actualMomentCorrection P (centers i) θ (strength i) Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k) ∧
          (y ≠ 0 → DifferentiableAt ℝ (radius P (centers i) θ (strength i) Ω) y ∧
            ‖gradient (radius P (centers i) θ (strength i) Ω) y‖ ≤ D) := by
  obtain ⟨R, hR, hRr, hRell, C, hC, D, hD, hb⟩ :=
    UniformAdaptedBounds.source_uniform_spatial_bounds (ι := ι) hell hr hrsep hA0 hΩ0 hk
  refine ⟨R, hR, hRr, hRell, C, hC, D, hD, ?_⟩
  intro strength centers i V θ Ω hsign hsep hV hdiv hDV hΩ
  have hs := stream_bounds hr hV hdiv hDV
  exact hb strength centers i (stream V (centers i)) θ Ω hsign hsep
    (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2) hΩ

end EulerLean.Patch.AdaptedVelocityStream
