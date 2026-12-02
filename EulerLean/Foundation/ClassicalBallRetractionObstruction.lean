/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.ClassicalDeterminantAction
import EulerLean.Foundation.SphereJacobianSingularity

/-!
# Actual classical obstruction to a smooth ball retraction

An ambient C2 map cannot send the closed unit ball to the unit sphere
and fix its sphere pointwise. Actual determinant integrability and action
equality are DERIVED by ClassicalDeterminantAction. Actual sphere-valued
germs have zero Jacobian determinant by SphereJacobianSingularity. The
identity map has its genuine identity Jacobian and positive finite ball
volume, giving the contradiction. No desired obstruction/action/IBP or
integrability certificate is assumed.

Classical adaptation of read-only LeanPDE pin
188c7213dc6d05ac2eb37bfaa612fac638d51d4e, file
PDE/Analysis/FixedPoint/Brouwer/SmoothObstruction.lean,
SHA256 142182cc18f078eeb588a480bddd00c82905bd03afc23106ea77993c4f6d86ea.
The generic weak null-Lagrangian boundary theorem is replaced by the
separately proved genuine classical determinant-action theorem. The
actual sphere-germ/determinant/positive-volume argument is preserved.
Unlike the original's positive-dimension surface, the verified proof here
also covers dimension zero: a unit-sphere-valued map on its nonempty
closed unit ball is already impossible. No positive-dimension fact is
silently assumed. Private sources are never edited, imported or built.
Apache-2.0 license: LICENSES/LeanPDE-Apache-2.0.txt.
This is the smooth obstruction only, not yet continuous Brouwer,
finite-box no-retraction or an Euler shooting construction.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.ClassicalBallRetractionObstruction
open Set Metric MeasureTheory Filter ClassicalJacobianPiola
open scoped Topology Matrix.Norms.Elementwise
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

theorem jacobianMatrix_id (x : Space n) : jacobianMatrix (id : Space n → Space n) x = 1 := by
  ext k i
  rw [jacobianMatrix_apply_eq_fderiv differentiableAt_id,fderiv_id]
  simp [Matrix.one_apply,EuclideanSpace.single]

theorem not_contDiff_unitBall_retraction {w : Space n → Space n}
    (hw : ContDiff ℝ 2 w) (hsphere : ∀ x ∈ closedBall (0:Space n) 1, ‖w x‖=1)
    (hboundary : EqOn w id (sphere (0:Space n) 1)) : False := by
  have hAction := ClassicalDeterminantAction.integral_eq_of_eqOn_sphere zero_lt_one hw contDiff_id hboundary
  have hZero : (∫ x : Space n in ball 0 1, (jacobianMatrix w x).det)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    apply SphereJacobianSingularity.det_jacobianMatrix_eq_zero_of_eventually_norm_eq
      (hw.differentiable (by norm_num) x) one_ne_zero
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hsphere y (ball_subset_closedBall hy)
  have hVolume : (0:ℝ)=volume.real (ball (0:Space n) 1) := by
    rw [hZero] at hAction
    simpa only [jacobianMatrix_id,Matrix.det_one,setIntegral_const,smul_eq_mul,mul_one] using hAction.2.2
  have hPositive : 0<volume.real (ball (0:Space n) 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume (0:Space n) zero_lt_one))
      (ne_of_lt (isBounded_ball.measure_lt_top (μ:=volume)))
  exact (ne_of_gt hPositive) hVolume.symm

end EulerLean.ClassicalBallRetractionObstruction
