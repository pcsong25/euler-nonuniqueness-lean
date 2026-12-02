import EulerLean.Vortex.Outgoing
import EulerLean.Foundation.KernelCancellation

/-!
# Spatial decay of the actual outgoing pair velocities

Source: Proposition2.2, PDF p.15, the cancellation estimate(2.14).
The conclusions below are spatial bounds at an actual state. Time growth,
global continuation and convergence of the asymptotic integrals are separate
obligations. No such dynamical conclusion is assumed here.
-/

noncomputable section

namespace EulerLean.Vortex.Outgoing

open Intrinsic

/-- The exact branch distance is bounded by two, uniformly along the branch. -/
theorem branch_pairVector_norm_le_two {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0)
    (hC : 0 < C z w) (hR : 1 ≤ R z w) : ‖pairVector z w‖ ≤ 2 := by
  have hd := (pair_geometry hz hw hA hV hC).1
  have hs : Real.sqrt (1 + R z w ^ 2) ≤ R z w + 1 := by
    have hr0 : 0 ≤ R z w := by linarith
    have hs0 := Real.sqrt_nonneg (1 + R z w ^ 2)
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + R z w ^ 2 by positivity)
    nlinarith
  have hn := norm_nonneg (pairVector z w)
  nlinarith

/-- Beyond a fixed large radius the midpoint norm is at least two. -/
theorem two_le_branch_pairMidpoint_norm {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0)
    (hC : 0 < C z w) (hR : 16 ≤ R z w) : 2 ≤ ‖pairMidpoint z w‖ := by
  have hm := (pair_geometry hz hw hA hV hC).2.1
  have hs : R z w ≤ Real.sqrt (1 + R z w ^ 2) := by
    have hs0 := Real.sqrt_nonneg (1 + R z w ^ 2)
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + R z w ^ 2 by positivity)
    nlinarith
  have hn := norm_nonneg (pairMidpoint z w)
  nlinarith

/-- The intervening kernel arguments stay outside the midpoint-radius ball. -/
theorem pair_kernel_arguments {m d : Plane} (hd : ‖d‖ ≤ ‖m‖) :
    ‖m‖ ≤ ‖2 * m‖ ∧ ‖m‖ ≤ ‖2 * m + d‖ ∧ ‖m‖ ≤ ‖2 * m - d‖ := by
  have htwo : ‖(2 : ℂ) * m‖ = 2 * ‖m‖ := by rw [norm_mul]; norm_num
  have hp := norm_sub_le (2 * m + d) d
  have hm := norm_add_le (2 * m - d) d
  rw [add_sub_cancel_right, htwo] at hp
  rw [sub_add_cancel, htwo] at hm
  refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg m]

/-- The actual pair-vector velocity has cubic spatial decay. -/
theorem pairVector_velocity_norm_le {z w : Plane}
    (hm : 0 < ‖pairMidpoint z w‖) (hd : ‖pairVector z w‖ ≤ ‖pairMidpoint z w‖) :
    ‖positiveVelocity z w - negativeVelocity z w‖ ≤
      2 * ‖pairVector z w‖ ^ 2 / ‖pairMidpoint z w‖ ^ 3 := by
  rw [pairVector_velocity]
  have hargs := pair_kernel_arguments hd
  exact norm_kernel_second_difference_le hm hargs.1 hargs.2.1 hargs.2.2

/-- The midpoint's departure from its mutual velocity has quadratic spatial decay. -/
theorem pairMidpoint_velocity_correction_norm_le {z w : Plane}
    (hm : 0 < ‖pairMidpoint z w‖) (hd : ‖pairVector z w‖ ≤ ‖pairMidpoint z w‖) :
    ‖(positiveVelocity z w + negativeVelocity z w) / 2 + kernel (pairVector z w)‖ ≤
      ‖pairVector z w‖ / ‖pairMidpoint z w‖ ^ 2 := by
  rw [pairMidpoint_velocity]
  have hcancel (a b : Plane) : -a + b / 2 + a = b / 2 := by ring
  rw [hcancel, norm_div]
  have hargs := pair_kernel_arguments hd
  have h := norm_kernel_symmetric_difference_le hm hargs.2.1 hargs.2.2
  norm_num
  have heq : 2 * ‖pairVector z w‖ / ‖pairMidpoint z w‖ ^ 2 =
      2 * (‖pairVector z w‖ / ‖pairMidpoint z w‖ ^ 2) := by ring
  rw [heq] at h
  linarith

/-- Both velocity-decay estimates on the actual large outgoing branch. -/
theorem branch_pair_velocity_decay {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0)
    (hC : 0 < C z w) (hR : 16 ≤ R z w) :
    ‖positiveVelocity z w - negativeVelocity z w‖ ≤ 8 / ‖pairMidpoint z w‖ ^ 3 ∧
      ‖(positiveVelocity z w + negativeVelocity z w) / 2 + kernel (pairVector z w)‖ ≤
        2 / ‖pairMidpoint z w‖ ^ 2 := by
  have hd := branch_pairVector_norm_le_two hz hw hA hV hC (by linarith)
  have hm := two_le_branch_pairMidpoint_norm hz hw hA hV hC hR
  have hm0 : 0 < ‖pairMidpoint z w‖ := by linarith
  have hdm : ‖pairVector z w‖ ≤ ‖pairMidpoint z w‖ := hd.trans hm
  constructor
  · apply (pairVector_velocity_norm_le hm0 hdm).trans
    apply div_le_div_of_nonneg_right _ (le_of_lt (pow_pos hm0 3))
    nlinarith [norm_nonneg (pairVector z w)]
  · apply (pairMidpoint_velocity_correction_norm_le hm0 hdm).trans
    exact div_le_div_of_nonneg_right hd (sq_nonneg _)

end EulerLean.Vortex.Outgoing
