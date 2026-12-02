/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.MatrixDeterminantDerivative
import EulerLean.Foundation.ClassicalBallDivergence
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual classical Jacobian columns and Piola cancellation

Rows index map components and columns index genuine coordinate derivatives.
Actual C2 germs give true mixed-derivative symmetry. Differentiating the
alternating determinant one column at a time then cancels the off-diagonal
terms in pairs, including at singular Jacobians and repeated selected
columns. Cofactor regularity is derived before its literal coordinate
divergence is shown to vanish. All natural dimensions are included.

Faithful read-only adaptation of LeanPDE at pin
188c7213dc6d05ac2eb37bfaa612fac638d51d4e:
* PDE/Analysis/Calculus/Jacobian/Basic.lean,
  SHA256 f09e96dcda5367bd90da51102ac057f65124ceee7aafeccf8988eefae210de0d;
* PDE/Analysis/Calculus/Jacobian/Piola.lean,
  SHA256 c5b036991b4d984147e8a1795a4583101628f8c0d646b2901791dd78350ac272.

The actual partial-derivative notation is expanded to primary fderiv
applied to Euclidean single directions. Column regularity and commutation
are derived directly from primary fderiv calculus and genuine C2 symmetry,
instead of importing the private FDeriv calculus/notation layers. The
alternating-column swap and finite skew cancellation retain the original
proof mechanism. Matrix determinant calculus and zero-normal-flux ball
divergence are separately proved compatible local prerequisites.
No private file is edited, imported or built. Full license:
LICENSES/LeanPDE-Apache-2.0.txt. No determinant-action invariance, boundary
obstruction, fixed point, no-retraction or shooting result is assumed or
asserted here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.ClassicalJacobianPiola
open EulerLean.MatrixDeterminantDerivative (detContinuousAlternating)
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n m : ℕ}

def jacobianColumn (u : Space n → Space m) (i : Fin n) (x : Space n) : Fin m → ℝ :=
  fun k => fderiv ℝ (fun y => u y k) x (EuclideanSpace.single i (1 : ℝ))

def jacobianMatrix (u : Space n → Space m) (x : Space n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k i => jacobianColumn u i x k

theorem jacobianMatrix_apply_eq_fderiv {u : Space n → Space m} {x : Space n}
    (hu : DifferentiableAt ℝ u x) (k : Fin m) (i : Fin n) :
    jacobianMatrix u x k i = fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) k := by
  have h := (EuclideanSpace.proj k : Space m →L[ℝ] ℝ).hasFDerivAt.comp x hu.hasFDerivAt
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h.fderiv

theorem contDiffAt_jacobianColumn {u : Space n → Space m} {x : Space n}
    (r : ℕ) (hu : ContDiffAt ℝ (r+1) u x) (j : Fin n) :
    ContDiffAt ℝ r (jacobianColumn u j) x := by
  apply contDiffAt_pi.mpr
  intro k
  have hk : ContDiffAt ℝ (r+1) (fun y => u y k) x := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj k : Space m →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu)
  exact (hk.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem second_coordinate_comm {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
    Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

theorem fderiv_jacobianColumn_comm {u : Space n → Space m} {x : Space n}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    fderiv ℝ (jacobianColumn u j) x (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ (jacobianColumn u i) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hcolumn (a : Fin n) := (contDiffAt_jacobianColumn 1 hu a).differentiableAt one_ne_zero
  rw [fderiv_pi (differentiableAt_pi.mp (hcolumn j)),
    fderiv_pi (differentiableAt_pi.mp (hcolumn i))]
  ext k
  have hk : ContDiffAt ℝ 2 (fun y => u y k) x := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj k : Space m →L[ℝ] ℝ).contDiff.contDiffAt.comp x hu)
  exact second_coordinate_comm hk i j

private theorem alternating_update_swap
    (c : Fin n → Fin n → ℝ) (e w : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    detContinuousAlternating (Function.update (Function.update c j e) i w) =
      -detContinuousAlternating (Function.update (Function.update c i e) j w) := by
  have hs :
      Function.update (Function.update c j e) i w =
        Function.update (Function.update c i e) j w ∘ Equiv.swap i j := by
    funext a
    by_cases hai : a = i
    · subst a
      simp
    by_cases haj : a = j
    · subst a
      simp [hij, hij.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj]
  rw [hs]
  exact detContinuousAlternating.toAlternatingMap.map_swap _ hij

/-- A cofactor of a selected Jacobian minor has one fewer derivative than the map.
This statement also covers repeated columns and singular matrices. -/
theorem contDiffAt_adjugate_jacobianMatrix_submatrix
    {m : ℕ} {u : Space n → Space m} {x : Space n}
    (r : ℕ) (hu : ContDiffAt ℝ (r + 1) u x)
    (σ : Fin m → Fin n) (k i : Fin m) :
    ContDiffAt ℝ r (fun y ↦ ((jacobianMatrix u y).submatrix id σ).adjugate i k) x := by
  have heq :
      (fun y ↦ ((jacobianMatrix u y).submatrix id σ).adjugate i k) =
        fun y ↦ detContinuousAlternating
          (Function.update (fun a ↦ jacobianColumn u (σ a) y) i (Pi.single k 1)) := by
    funext y
    exact MatrixDeterminantDerivative.adjugate_eq_det_update_column _ k i
  rw [heq]
  apply
    (detContinuousAlternating (ι := Fin m)).toContinuousMultilinearMap.contDiff.contDiffAt.comp x
  apply contDiffAt_pi.mpr
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [Function.update_self] using
      (contDiffAt_const (𝕜 := ℝ) (c := (Pi.single k 1 : Fin m → ℝ)) (x := x))
  · simpa only [Function.update_of_ne hji] using contDiffAt_jacobianColumn r hu (σ j)

private theorem partialDeriv_adjugate_jacobianMatrix_submatrix
    {m : ℕ} {u : Space n → Space m} {x : Space n} (hu : ContDiffAt ℝ 2 u x)
    (σ : Fin m → Fin n) (k i : Fin m) :
    fderiv ℝ (fun y ↦ ((jacobianMatrix u y).submatrix id σ).adjugate i k) x (EuclideanSpace.single (σ i) (1:ℝ)) =
      ∑ j, if j = i then 0 else
        detContinuousAlternating
          (Function.update (Function.update (fun a ↦ jacobianColumn u (σ a) x)
            i (Pi.single k 1)) j (fderiv ℝ (jacobianColumn u (σ j)) x
              (EuclideanSpace.single (σ i) (1 : ℝ)))) := by
  let g : Fin m → Space n → Fin m → ℝ :=
    fun j y ↦ Function.update (fun a ↦ jacobianColumn u (σ a) y) i (Pi.single k 1) j
  have hg (j : Fin m) : DifferentiableAt ℝ (g j) x := by
    by_cases hji : j = i
    · subst j
      simpa only [g, Function.update_self] using
        (differentiableAt_const (𝕜 := ℝ) (c := (Pi.single k 1 : Fin m → ℝ)) (x := x))
    · simpa only [g, Function.update_of_ne hji] using
        (contDiffAt_jacobianColumn 1 hu (σ j)).differentiableAt one_ne_zero
  have hcofactor :
      (fun y ↦ ((jacobianMatrix u y).submatrix id σ).adjugate i k) =
        fun y ↦ detContinuousAlternating (g · y) := by
    funext y
    exact MatrixDeterminantDerivative.adjugate_eq_det_update_column _ k i
  rw [hcofactor,
    fderiv_continuousAlternatingMap_apply_apply (differentiableAt_const _) hg]
  simp only [fderiv_const_apply, zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    zero_add]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst j
    simp [g]
  · simp only [hji, ↓reduceIte]
    have hj : g j = jacobianColumn u (σ j) := by
      funext y
      exact Function.update_of_ne hji _ _
    rw [hj]

/-- Piola cancellation for a square minor of a rectangular Jacobian.
The derivative directions are the selected columns. Neither injectivity of the
selection nor invertibility of the minor is needed. -/
theorem sum_partialDeriv_adjugate_jacobianMatrix_submatrix_eq_zero
    {m : ℕ} {u : Space n → Space m} {x : Space n} (hu : ContDiffAt ℝ 2 u x)
    (σ : Fin m → Fin n) (k : Fin m) :
    ∑ i, fderiv ℝ (fun y ↦ ((jacobianMatrix u y).submatrix id σ).adjugate i k) x (EuclideanSpace.single (σ i) (1:ℝ)) = 0 := by
  let t (i j : Fin m) : ℝ := if j = i then 0 else
    detContinuousAlternating
      (Function.update (Function.update (fun a ↦ jacobianColumn u (σ a) x)
        i (Pi.single k 1)) j (fderiv ℝ (jacobianColumn u (σ j)) x
          (EuclideanSpace.single (σ i) (1 : ℝ))))
  have hskew (i j : Fin m) : t j i = -t i j := by
    by_cases hij : i = j
    · subst j
      simp [t]
    · simp only [t, hij, Ne.symm hij, ↓reduceIte]
      rw [fderiv_jacobianColumn_comm hu (σ j) (σ i)]
      exact alternating_update_swap _ _ _ hij
  have hsum : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
    calc
      (∑ i, ∑ j, t i j) = ∑ j, ∑ i, t i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -t j i := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hskew j i
      _ = -(∑ j, ∑ i, t j i) := by simp only [Finset.sum_neg_distrib]
  simp_rw [partialDeriv_adjugate_jacobianMatrix_submatrix hu]
  change (∑ i, ∑ j, t i j) = 0
  linarith

/-- Piola's identity for a Jacobian at a `C²` germ. The cofactor's row `k` is
`fun i ↦ adjugate (jacobianMatrix u x) i k`, including at singular Jacobians. -/
theorem sum_partialDeriv_adjugate_jacobianMatrix_eq_zero
    {u : Space n → Space n} {x : Space n} (hu : ContDiffAt ℝ 2 u x) (k : Fin n) :
    ∑ i, fderiv ℝ (fun y ↦ (jacobianMatrix u y).adjugate i k) x (EuclideanSpace.single i (1:ℝ)) = 0 := by
  simpa only [Matrix.submatrix_id_id, id_eq] using
    sum_partialDeriv_adjugate_jacobianMatrix_submatrix_eq_zero hu id k

/-- On an open domain, `C²` regularity on the domain suffices for Piola's identity at
each of its points. No regularity across the boundary is required. -/
theorem sum_partialDeriv_adjugate_jacobianMatrix_eq_zero_on
    {Ω : Set (Space n)} (hΩ : IsOpen Ω) {u : Space n → Space n}
    (hu : ContDiffOn ℝ 2 u Ω) {x : Space n} (hx : x ∈ Ω) (k : Fin n) :
    ∑ i, fderiv ℝ (fun y ↦ (jacobianMatrix u y).adjugate i k) x (EuclideanSpace.single i (1:ℝ)) = 0 :=
  sum_partialDeriv_adjugate_jacobianMatrix_eq_zero (hu.contDiffAt (hΩ.mem_nhds hx)) k


/-- The actual cofactor row, as a Euclidean vector field. -/
def cofactorRow (u : Space n → Space n) (k : Fin n) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun i => (jacobianMatrix u x).adjugate i k)

theorem contDiffAt_cofactorRow {u : Space n → Space n} {x : Space n}
    (r : ℕ) (hu : ContDiffAt ℝ (r+1) u x) (k : Fin n) :
    ContDiffAt ℝ r (cofactorRow u k) x := by
  have h : ContDiffAt ℝ r (fun y i => (jacobianMatrix u y).adjugate i k) x :=
    contDiffAt_pi.mpr (fun i => by
      simpa only [Matrix.submatrix_id_id] using
        contDiffAt_adjugate_jacobianMatrix_submatrix r hu id k i)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.contDiffAt.comp x h

theorem contDiff_cofactorRow {u : Space n → Space n} (r : ℕ)
    (hu : ContDiff ℝ (r+1) u) (k : Fin n) : ContDiff ℝ r (cofactorRow u k) := by
  exact contDiff_iff_contDiffAt.mpr (fun x => contDiffAt_cofactorRow r hu.contDiffAt k)

/-- Literal actual-coordinate divergence, including singular Jacobians. -/
theorem divergence_cofactorRow_eq_zero {u : Space n → Space n} {x : Space n}
    (hu : ContDiffAt ℝ 2 u x) (k : Fin n) :
    ClassicalBallDivergence.divergence (cofactorRow u k) x = 0 := by
  exact sum_partialDeriv_adjugate_jacobianMatrix_eq_zero hu k

theorem divergence_cofactorRow_eq_zero_on {O : Set (Space n)} (hO : IsOpen O)
    {u : Space n → Space n} (hu : ContDiffOn ℝ 2 u O) {x : Space n}
    (hx : x ∈ O) (k : Fin n) :
    ClassicalBallDivergence.divergence (cofactorRow u k) x = 0 :=
  divergence_cofactorRow_eq_zero (hu.contDiffAt (hO.mem_nhds hx)) k

end EulerLean.ClassicalJacobianPiola
