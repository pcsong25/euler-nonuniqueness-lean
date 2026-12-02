/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.ClassicalJacobianPiola

/-!
# Actual cofactor flux and zero-boundary first variation

For actual ambient C2 u and C1 v, the concrete vector field has component
F_i = sum_k v_k adj(Ju)_{i,k}. Its true C1 regularity precedes the actual
product-rule divergence identity. Genuine Piola cancellation leaves the
literal determinant differential detDerivative(Ju)(Jv).

When v is zero on the sphere of a positive-radius ball, the actual flux
is zero there. The separately proved classical zero-normal-flux theorem
therefore derives genuine first-variation integrability BEFORE its zero
integral. There is no assigned derivative, incoming integrability, weak
or trace certificate, action invariance or determinant obstruction.
All natural dimensions are included.

This is the classical flux step of the null-Lagrangian mechanism used by
the read-only LeanPDE Brouwer branch at pin
188c7213dc6d05ac2eb37bfaa612fac638d51d4e. It uses only compatible local
actual Piola/determinant/divergence proofs and primary calculus; no
private BoundaryAction/Sobolev import or private edit/build occurs.
The dependent compatible adaptations preserve their precise per-file
provenance and Apache-2.0 license in LICENSES/LeanPDE-Apache-2.0.txt.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.ClassicalCofactorFlux
open ClassicalJacobianPiola MatrixDeterminantDerivative Set MeasureTheory
open scoped Topology
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def cofactorFlux (u v : Space n → Space n) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun i => ∑ k, v x k * (jacobianMatrix u x).adjugate i k)

theorem contDiff_cofactorFlux {u v : Space n → Space n}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) : ContDiff ℝ 1 (cofactorFlux u v) := by
  have h : ContDiff ℝ 1 (fun x i => ∑ k, v x k * (jacobianMatrix u x).adjugate i k) := by
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.sum
    intro k _
    have hAdj : ContDiff ℝ 1 (fun x => (jacobianMatrix u x).adjugate i k) := by
      simpa only [Function.comp_def] using!
        ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).contDiff.comp (contDiff_cofactorRow 1 hu k))
    have hV : ContDiff ℝ 1 (fun x => v x k) := by
      simpa only [Function.comp_def] using!
        ((EuclideanSpace.proj k : Space n →L[ℝ] ℝ).contDiff.comp hv)
    exact hV.mul hAdj
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp h

theorem divergence_cofactorFlux {u v : Space n → Space n} {x : Space n}
    (hu : ContDiffAt ℝ 2 u x) (hv : DifferentiableAt ℝ v x) :
    ClassicalBallDivergence.divergence (cofactorFlux u v) x =
      detDerivative (jacobianMatrix u x) (jacobianMatrix v x) := by
  have hAdj (i k : Fin n) : DifferentiableAt ℝ
      (fun y => (jacobianMatrix u y).adjugate i k) x := by
    exact (contDiffAt_adjugate_jacobianMatrix_submatrix 1 hu id k i).differentiableAt one_ne_zero
  have hV (k : Fin n) : DifferentiableAt ℝ (fun y => v y k) x := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj k : Space n →L[ℝ] ℝ).differentiableAt.comp x hv)
  have hd (i : Fin n) :
      fderiv ℝ (fun y => ∑ k, v y k * (jacobianMatrix u y).adjugate i k) x
        (EuclideanSpace.single i (1:ℝ)) =
      ∑ k, (v x k * fderiv ℝ (fun y => (jacobianMatrix u y).adjugate i k) x
        (EuclideanSpace.single i (1:ℝ)) +
        (jacobianMatrix u x).adjugate i k * jacobianMatrix v x k i) := by
    have hSum := fderiv_fun_sum (u:=Finset.univ)
      (A:=fun k => fun y : Space n => v y k * (jacobianMatrix u y).adjugate i k)
      (fun k _ => (hV k).fun_mul (hAdj i k))
    have hApply := congrArg (fun L : Space n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hSum
    have hApply' :
        fderiv ℝ (fun y => ∑ k, v y k * (jacobianMatrix u y).adjugate i k) x
          (EuclideanSpace.single i (1:ℝ)) =
        ∑ k, fderiv ℝ (fun y => v y k * (jacobianMatrix u y).adjugate i k) x
          (EuclideanSpace.single i (1:ℝ)) := by
      simpa only [sum_apply] using! hApply
    rw [hApply']
    apply Finset.sum_congr rfl
    intro k _
    have hm := (hV k).hasFDerivAt.mul (hAdj i k).hasFDerivAt
    have hh := congrArg (fun L : Space n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hm.fderiv
    simpa only [add_apply, smul_apply, smul_eq_mul, jacobianMatrix, jacobianColumn, Matrix.of_apply] using! hh
  change (∑ i, fderiv ℝ (fun y => ∑ k, v y k * (jacobianMatrix u y).adjugate i k) x
    (EuclideanSpace.single i (1:ℝ))) = _
  simp_rw [hd]
  rw [detDerivative_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_partialDeriv_adjugate_jacobianMatrix_eq_zero hu k, mul_zero, zero_add]

theorem pairing_integral_eq_zero {R : ℝ} (hR : 0 < R)
    {u v : Space n → Space n} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hz : ∀ x : Space n, ‖x‖=R → v x=0) :
    IntegrableOn (fun x => detDerivative (jacobianMatrix u x) (jacobianMatrix v x)) (Metric.ball 0 R) ∧
      (∫ x : Space n in Metric.ball 0 R,
        detDerivative (jacobianMatrix u x) (jacobianMatrix v x)) = 0 := by
  have hNormal (x : Space n) (hx : ‖x‖=R) : inner ℝ (cofactorFlux u v x) x = 0 := by
    have he : cofactorFlux u v x = 0 := by
      ext i
      simp only [cofactorFlux, hz x hx, PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [he, inner_zero_left]
  have hD : ClassicalBallDivergence.divergence (cofactorFlux u v) =
      fun x => detDerivative (jacobianMatrix u x) (jacobianMatrix v x) :=
    funext (fun x => divergence_cofactorFlux hu.contDiffAt (hv.differentiable one_ne_zero x))
  simpa only [hD] using
    ClassicalBallDivergence.integral_eq_zero hR (contDiff_cofactorFlux hu hv) hNormal

end EulerLean.ClassicalCofactorFlux
