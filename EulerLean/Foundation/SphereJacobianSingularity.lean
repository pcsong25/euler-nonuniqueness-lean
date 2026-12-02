/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.ClassicalJacobianPiola
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual singularity of a sphere-valued Jacobian

Read-only LeanPDE pin `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`:
* `PDE/Analysis/InnerProductSpace/Calculus/Sphere.lean`, SHA256 `328d367b455e362e628fbb1333da6a318e4a7866dc5928ef017d5b6a7a851b0f`;
* `PDE/Analysis/Calculus/Jacobian/Sphere.lean`, SHA256 `cd870159ec1122f973f155d7d2f0ad8996efc9e941d8f4eea2f1ee52eeaa4659`;
Actual theorem types and proof bodies are preserved, except expanding the
private Euclidean notation and using the locally proved actual Jacobian
bridge. Sphere-germ orthogonality is derived by differentiating the actual
norm square before deriving singularity. No inverse, derivative certificate,
determinant-action identity or obstruction is assumed. Only compatible
module/public/import/namespace/notation surfaces change; private sources
are never edited, imported or built. Full retained Apache-2.0 license:
`LICENSES/LeanPDE-Apache-2.0.txt`.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.SphereJacobianSingularity
open Filter Matrix EulerLean.ClassicalJacobianPiola
open scoped Topology InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every derivative vector of a locally sphere-valued map is orthogonal to its value. -/
theorem inner_fderiv_eq_zero_of_eventually_norm_eq {f : E → H} {x : E} {r : ℝ}
    (hf : DifferentiableAt ℝ f x) (hr : ∀ᶠ y in 𝓝 x, ‖f y‖ = r) (v : E) :
    ⟪f x, fderiv ℝ f x v⟫_ℝ = 0 := by
  have hconst : (fun y ↦ ‖f y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ r ^ 2 :=
    hr.mono fun _ hy ↦ congrArg (fun t : ℝ ↦ t ^ 2) hy
  have hzero := hf.hasFDerivAt.norm_sq.unique
    ((hasFDerivAt_const (r ^ 2) x).congr_of_eventuallyEq hconst)
  have hv := congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hzero
  simpa using hv


/-- A differentiable germ valued in a sphere of nonzero radius has zero Jacobian determinant. -/
theorem det_jacobianMatrix_eq_zero_of_eventually_norm_eq {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hw : DifferentiableAt ℝ w x) (hr : r ≠ 0)
    (hsphere : ∀ᶠ y in 𝓝 x, ‖w y‖ = r) : (jacobianMatrix w x).det = 0 := by
  classical
  by_contra hdet
  have hkernel : (fun k ↦ w x k) ᵥ* jacobianMatrix w x = 0 := by
    ext i
    simp only [vecMul, dotProduct, jacobianMatrix_apply_eq_fderiv hw, Pi.zero_apply]
    have hi := inner_fderiv_eq_zero_of_eventually_norm_eq hw hsphere
      (EuclideanSpace.single i (1 : ℝ))
    simpa [PiLp.inner_apply, mul_comm] using hi
  have hzero := Matrix.eq_zero_of_vecMul_eq_zero hdet hkernel
  have hwzero : w x = 0 := by
    ext k
    exact congrFun hzero k
  have hnorm := hsphere.self_of_nhds
  rw [hwzero, norm_zero] at hnorm
  exact hr hnorm.symm


end EulerLean.SphereJacobianSingularity
