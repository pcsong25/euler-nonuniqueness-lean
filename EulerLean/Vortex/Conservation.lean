import EulerLean.Vortex.PointVortex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Conservation of the isolated four-vortex squared-radius difference

Source: Section 2.1, Proposition 2.1, PDF pp. 12–13. The scalar
`A = |z|² - |w|²` has zero derivative along the actual isolated vector field.

The algebraic cancellation below also holds at collisions for our zero-extended
kernel. This does not assert existence of point-vortex trajectories there.
No flow existence or full shape-equation theorem is asserted here.
-/

namespace EulerLean.Vortex

/-- The normalized Biot–Savart kernel is orthogonal to its radial argument. -/
theorem inner_self_kernel (z : Plane) : inner ℝ z (kernel z) = 0 := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, kernel_re, kernel_im]
  ring

/-- Real dilations preserve the radial orthogonality of the kernel. -/
theorem inner_self_kernel_dilation (r : ℝ) (z : Plane) :
    inner ℝ z (kernel ((r : ℂ) * z)) = 0 := by
  rw [kernel_real_dilation, real_inner_smul_right, inner_self_kernel, mul_zero]

/-- Pairwise cancellation gives equal rates of the two squared radii.
This is the algebraic identity behind `A' = 0` in Proposition 2.1. -/
theorem radial_rates_eq (z w : Plane) :
    inner ℝ z (positiveVelocity z w) = inner ℝ w (negativeVelocity z w) := by
  have hm := inner_self_kernel (z - w)
  have hp := inner_self_kernel (z + w)
  have hz : inner ℝ z (kernel (2 * z)) = 0 := by
    simpa using inner_self_kernel_dilation 2 z
  have hw : inner ℝ w (kernel (2 * w)) = 0 := by
    simpa using inner_self_kernel_dilation 2 w
  have hswap : w - z = -(z - w) := by abel
  have hsum : w + z = z + w := add_comm w z
  simp only [inner_sub_left, inner_add_left] at hm hp
  simp only [positiveVelocity, negativeVelocity, hswap, hsum, kernel_neg,
    inner_sub_right, inner_add_right, inner_neg_right, hz, hw]
  linarith

/-- The complex-coordinate form of the squared-radius rate cancellation. -/
theorem normSq_rates_eq (z w : Plane) :
    2 * ((star z) * positiveVelocity z w).re =
      2 * ((star w) * negativeVelocity z w).re := by
  have h := radial_rates_eq z w
  simpa only [Complex.inner, Complex.star_def, mul_comm] using congrArg (2 * ·) h

/-- Along differentiable paths satisfying the isolated ODE at the time in
question, the actual squared-radius difference has derivative zero. -/
theorem hasDerivAt_radiusDifference {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t) :
    HasDerivAt (fun s => Complex.normSq (z s) - Complex.normSq (w s)) 0 t := by
  have hd : HasDerivAt (fun s => ‖z s‖ ^ 2 - ‖w s‖ ^ 2)
      (2 * inner ℝ (z t) (positiveVelocity (z t) (w t)) -
        2 * inner ℝ (w t) (negativeVelocity (z t) (w t))) t :=
    hz.norm_sq.sub hw.norm_sq
  rw [radial_rates_eq, sub_self] at hd
  simpa only [Complex.normSq_eq_norm_sq] using hd

end EulerLean.Vortex
