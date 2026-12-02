import EulerLean.Patch.PointEnergyTransport

/-!
# The original kernel-only point rate under actual spatial matching

Source: PDF p.76, the point expression before (7.3). The identically
ZERO exterior scalar has genuine zero spatial and full time derivative.
Actual spatial matching at the current centers identifies its point
velocity as the full prescribed point velocity minus the actual field.
The skew-perpendicular pairing therefore gives a PLUS base-work sum.

This is finite selected-time algebra only. No separation, point/centroid
jet, Pe time derivative, regularity, integrability, ODE or energy law is
assumed or inferred. All labels, strengths, centers and original times
are retained. The values deriv(b_i) may be used without asserting that
those totalized values are genuine jets of the center paths.
-/

noncomputable section
namespace EulerLean.Patch.PointKernelRateMatching
open Set Filter Euler AdaptedRadius PointEnergyVelocity
open scoped Topology

theorem pointVelocity_zero_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (P : ℝ × Plane → ℝ)
    (V : ℝ × Plane → Plane) (t : ℝ)
    (hstream : ∀ i, perp (gradient (fun x => P (t, x)) (b i t)) = V (t, b i t)) (i : ι) :
    pointVelocity ε b (fun _ => 0) t i = pointVelocity ε b P t i - V (t, b i t) := by
  simp only [pointVelocity, gradient_fun_const, perp_zero, add_zero, hstream i, add_sub_cancel_right]

/-- The exact PLUS sign is forced by the original perpendicular skew
pairing, after removing the genuine zero-scalar time derivative. -/
theorem rate_zero_eq_full_point_and_base_work {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (P : ℝ × Plane → ℝ)
    (V : ℝ × Plane → Plane) (t : ℝ)
    (hstream : ∀ i, perp (gradient (fun x => P (t, x)) (b i t)) = V (t, b i t)) :
    PointEnergyTransport.rate ε b (fun _ => 0) t =
      (∑ i, ε i * inner ℝ (perp (pointVelocity ε b P t i)) (deriv (b i) t)) +
        ∑ i, ε i * inner ℝ (perp (deriv (b i) t)) (V (t, b i t)) := by
  have hskew (i : ι) : inner ℝ (perp (V (t, b i t))) (deriv (b i) t) =
      -inner ℝ (perp (deriv (b i) t)) (V (t, b i t)) := by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, perp_re, perp_im]
    ring
  unfold PointEnergyTransport.rate velocityRate
  simp only [fderiv_const_apply, zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
  simp_rw [pointVelocity_zero_eq_sub ε b P V t hstream, perp_sub, inner_sub_left, hskew]
  simp only [sub_neg_eq_add, mul_add, Finset.sum_add_distrib]

end EulerLean.Patch.PointKernelRateMatching
