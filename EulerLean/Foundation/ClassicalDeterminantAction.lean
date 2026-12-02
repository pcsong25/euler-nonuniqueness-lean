/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.ClassicalCofactorFlux
import Mathlib.Analysis.Calculus.ParametricIntegral
import EulerLean.Imported.LeanPDE.CompactFamilyBound

/-!
# Classical determinant action depends on the actual sphere values

Actual ambient C2 maps f and g that agree on a positive-radius sphere
have equal integrals of their ACTUAL Jacobian determinants over its ball.
Both genuine determinant integrabilities are included in the conclusion.
All natural dimensions, including zero, are retained.

The spatial Jacobian of f+t*(g-f) is FIRST identified with the actual
affine Jacobian family. The primary determinant differential then gives
its TRUE time derivative. The already proved concrete cofactor flux
supplies genuine first-variation integrability and zero integral BEFORE
any differentiation of the action. Actual joint continuity and compact
closed-ball bounds provide the local integrable domination required by
the primary derivative-under-integral theorem. The actual action has
zero derivative everywhere and is constant by the primary mean value
theorem. No action/rate/integrability/trace/IBP certificate is input.

This classical proof uses the same determinant/Piola null-Lagrangian
mechanism as the read-only LeanPDE Brouwer branch at pin
188c7213dc6d05ac2eb37bfaa612fac638d51d4e, through compatible local
actual determinant, Piola and flux proofs with recorded per-file
provenance. It avoids the generic weak BoundaryAction/Sobolev imports.
No private original is edited, imported or built. Apache-2.0 license:
LICENSES/LeanPDE-Apache-2.0.txt. No fixed point, no-retraction, shooting,
PDE extension or exact Euler main-theorem conclusion is asserted here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.ClassicalDeterminantAction
open ClassicalJacobianPiola MatrixDeterminantDerivative Set MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

theorem jacobianMatrix_add_const_smul {f v : Space n → Space n} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    jacobianMatrix (fun y => f y+t • v y) x = jacobianMatrix f x+t • jacobianMatrix v x := by
  ext k i
  have hAdd : HasFDerivAt (fun y => f y+t • v y)
      (fderiv ℝ f x+t • fderiv ℝ v x) x := by
    simpa only [Pi.add_apply] using! (hf.hasFDerivAt.add (hv.hasFDerivAt.const_smul t))
  have he := congrArg (fun A : Space n →L[ℝ] Space n => A (EuclideanSpace.single i 1) k) hAdd.fderiv
  have hActual := (jacobianMatrix_apply_eq_fderiv hAdd.differentiableAt k i).trans he
  simpa only [add_apply,smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    Matrix.add_apply,Matrix.smul_apply,jacobianMatrix_apply_eq_fderiv hf,
    jacobianMatrix_apply_eq_fderiv hv] using! hActual

theorem continuous_jacobianMatrix {u : Space n → Space n} (hu : ContDiff ℝ 1 u) :
    Continuous (jacobianMatrix u) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  have h : Continuous (jacobianColumn u i) := continuous_iff_continuousAt.mpr
    (fun x => (contDiffAt_jacobianColumn 0 hu.contDiffAt i).continuousAt)
  exact (continuous_apply k).comp h

private theorem continuous_detDerivative :
    Continuous (detDerivative (ι:=Fin n)) := by
  have he : detDerivative (ι:=Fin n) = fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    funext (fun P => (hasFDerivAt_det P).fderiv.symm)
  rw [he]
  exact (contDiff_det (r:=1)).continuous_fderiv one_ne_zero

theorem integral_eq_of_eqOn_sphere {R : ℝ} (hR : 0 < R)
    {f g : Space n → Space n} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hBoundary : Set.EqOn f g (Metric.sphere (0:Space n) R)) :
    IntegrableOn (fun x => (jacobianMatrix f x).det) (Metric.ball 0 R) ∧
    IntegrableOn (fun x => (jacobianMatrix g x).det) (Metric.ball 0 R) ∧
    (∫ x : Space n in Metric.ball 0 R, (jacobianMatrix f x).det) =
      ∫ x : Space n in Metric.ball 0 R, (jacobianMatrix g x).det := by
  let v := fun x => g x-f x
  have hv : ContDiff ℝ 2 v := hg.sub hf
  have hz (x : Space n) (hx : ‖x‖=R) : v x=0 := by
    exact sub_eq_zero.mpr (hBoundary (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).symm
  let M := fun t : ℝ => fun x : Space n => jacobianMatrix f x+t • jacobianMatrix v x
  have hJac (t : ℝ) (x : Space n) :
      jacobianMatrix (fun y => f y+t • v y) x=M t x :=
    jacobianMatrix_add_const_smul (hf.differentiable (by norm_num) x)
      (hv.differentiable (by norm_num) x) t
  let W := fun t : ℝ => fun x : Space n => (M t x).det
  let D := fun t : ℝ => fun x : Space n => detDerivative (M t x) (jacobianMatrix v x)
  have hJf := continuous_jacobianMatrix (hf.of_le (by norm_num))
  have hJv := continuous_jacobianMatrix (hv.of_le (by norm_num))
  have hM : Continuous (Function.uncurry M) :=
    (hJf.comp continuous_snd).add (continuous_fst.smul (hJv.comp continuous_snd))
  have hW : Continuous (Function.uncurry W) := hM.matrix_det
  have hD : Continuous (Function.uncurry D) :=
    (continuous_detDerivative.comp hM).clm_apply (hJv.comp continuous_snd)
  have hPair (t : ℝ) : IntegrableOn (D t) (Metric.ball 0 R) ∧
      (∫ x : Space n in Metric.ball 0 R, D t x)=0 := by
    have h := ClassicalCofactorFlux.pairing_integral_eq_zero hR
      (hf.add (hv.const_smul t)) (hv.of_le (by norm_num)) hz
    simpa only [hJac] using! h
  have hWI (t : ℝ) : IntegrableOn (W t) (Metric.ball 0 R) :=
    (((hW.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
      (isCompact_closedBall (0:Space n) R)).mono_set Metric.ball_subset_closedBall
  have hWJet (x : Space n) (t : ℝ) : HasDerivAt (fun s => W s x) (D t x) t := by
    have hMJet : HasDerivAt (fun s : ℝ => M s x) (jacobianMatrix v x) t := by
      simpa only [one_smul] using!
        (((hasDerivAt_id t).smul_const (jacobianMatrix v x)).const_add (jacobianMatrix f x))
    exact (hasFDerivAt_det (M t x)).comp_hasDerivAt t hMJet
  have hIJet (t : ℝ) : HasDerivAt (fun s => ∫ x : Space n in Metric.ball 0 R, W s x) 0 t := by
    obtain ⟨U,hU,C,_hSub,hBound⟩ := hD.continuousOn.exists_bound_nhds_of_isCompact
      isOpen_univ (isCompact_closedBall (0:Space n) R) (mem_univ t)
    have hCI : IntegrableOn (fun _ : Space n => C) (Metric.ball 0 R) :=
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0:Space n) R)).mono_set
        Metric.ball_subset_closedBall
    have hDom : ∀ᵐ x ∂(volume.restrict (Metric.ball (0:Space n) R)), ∀ s ∈ U, ‖D s x‖≤C :=
      ae_restrict_of_forall_mem measurableSet_ball
        (fun x hx s hs => hBound s hs x (Metric.ball_subset_closedBall hx))
    have hDiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Metric.ball (0:Space n) R))
      hU (Eventually.of_forall (fun s => (hWI s).aestronglyMeasurable)) (hWI t)
      (hPair t).1.aestronglyMeasurable hDom hCI
      (Eventually.of_forall (fun x s _ => hWJet x s))
    simpa only [(hPair t).2] using! hDiff.2
  have hConst := is_const_of_deriv_eq_zero (fun t => (hIJet t).differentiableAt)
    (fun t => (hIJet t).deriv) 0 1
  have hAt0 (x : Space n) : M 0 x=jacobianMatrix f x := by
    simp only [M,zero_smul,add_zero]
  have hAt1 (x : Space n) : M 1 x=jacobianMatrix g x := by
    have he : (fun y => f y+(1:ℝ) • v y)=g := by
      funext y
      dsimp only [v]
      rw [one_smul,←add_sub_assoc,add_sub_cancel_left]
    exact (hJac 1 x).symm.trans (congrArg (fun u => jacobianMatrix u x) he)
  refine ⟨?_,?_,?_⟩
  · simpa only [W,hAt0] using hWI 0
  · simpa only [W,hAt1] using hWI 1
  · simpa only [W,hAt0,hAt1] using hConst

end EulerLean.ClassicalDeterminantAction
