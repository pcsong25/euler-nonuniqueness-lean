/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A fixed spatial direction commutes with every actual derivative

Source: read-only LeanPDE revision188c7213dc6d05ac2eb37bfaa612fac638d51d4e,
PDE/Analysis/Calculus/IteratedFDerivSymmetry.lean, SHA256 97e2e56cb1107d17ca9694916a2845f46fa953ec5253b70f9668fccf40029b06.
License LICENSES/LeanPDE-Apache-2.0.txt; original header retained.

Adaptation: the original leading-two-direction swap and induction moving
an inserted direction to the front are localized to one OPEN spatial
set. Function identities are replaced by genuine neighborhood equalities
before differentiating; the original function is unchanged outside the
open set. Only the final direction is needed, so the induction is on
snoc. The final theorem exports the literal Frechet/operator identity.
Primary real C2 symmetry is proved content, never an assumed tensor jet.

For source PDF pp.30--32, (4.5), this is a spatial calculus prerequisite.
No temporal derivative, joint spacetime smoothness or Euler estimate is
assumed or asserted. Callers must derive actual spatial infinity.
-/

noncomputable section
namespace EulerLean.DirectionalSpatialDerivative
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem swap_front {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : E} (hx : x ∈ U)
    (n : ℕ) (a b : E) (r : Fin n → E) :
    iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b r))=
      iteratedFDeriv ℝ (n+2) f x (Fin.cons b (Fin.cons a r)) := by
  let g : E → F := fun z => iteratedFDeriv ℝ n f z r
  have hIter (z : E) (hz : z ∈ U) : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) z :=
    ((hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl (2+n)))
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F r).contDiff.contDiffAt.comp x (hIter x hx)
  have hiter_succ (z : E) (hz : z ∈ U) : DifferentiableAt ℝ (iteratedFDeriv ℝ (n+1) f) z :=
    ((hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl (1+(n+1)))).differentiableAt one_ne_zero
  have hinner (c : E) :
      (fun z => iteratedFDeriv ℝ (n+1) f z (Fin.cons c r)) =ᶠ[𝓝 x]
        (fun z => fderiv ℝ g z c) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [iteratedFDeriv_succ_apply_left]
    exact (fderiv_continuousMultilinear_apply_const_apply ((hIter z hz).differentiableAt two_ne_zero) r c).symm
  have hfull (c d : E) :
      iteratedFDeriv ℝ (n+2) f x (Fin.cons c (Fin.cons d r))=
        fderiv ℝ (fderiv ℝ g) x c d := by
    rw [iteratedFDeriv_succ_apply_left]
    simp only [Fin.cons_zero,Fin.tail_cons]
    rw [←fderiv_continuousMultilinear_apply_const_apply (hiter_succ x hx) (Fin.cons d r) c]
    rw [(hinner d).fderiv_eq]
    rw [fderiv_clm_apply]
    · simp
    · exact (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    · exact differentiableAt_const d
  rw [hfull a b,hfull b a]
  exact (hg.isSymmSndFDerivAt (by norm_num)).eq a b

theorem snoc_eq_cons {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) {x : E} (hx : x ∈ U)
    (r : Fin n → E) (v : E) :
    iteratedFDeriv ℝ (n+1) f x (Fin.snoc r v)=
      iteratedFDeriv ℝ (n+1) f x (Fin.cons v r) := by
  induction n generalizing x with
  | zero => congr 1; funext i; fin_cases i; rfl
  | succ n ih =>
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ (n+1) f) x :=
      ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl (1+(n+1)))).differentiableAt one_ne_zero
    have heq : (fun z => iteratedFDeriv ℝ (n+1) f z (Fin.snoc (Fin.tail r) v)) =ᶠ[𝓝 x]
        (fun z => iteratedFDeriv ℝ (n+1) f z (Fin.cons v (Fin.tail r))) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact ih hz (Fin.tail r)
    have hr : r=Fin.cons (r 0) (Fin.tail r) := (Fin.cons_self_tail r).symm
    rw [hr,←Fin.cons_snoc_eq_snoc_cons]
    calc
      _ = fderiv ℝ (fun z => iteratedFDeriv ℝ (n+1) f z (Fin.snoc (Fin.tail r) v)) x (r 0) :=
        hD.iteratedFDeriv_succ_apply_left'
      _ = fderiv ℝ (fun z => iteratedFDeriv ℝ (n+1) f z (Fin.cons v (Fin.tail r))) x (r 0) := by
        rw [heq.fderiv_eq]
      _ = iteratedFDeriv ℝ (n+2) f x (Fin.cons (r 0) (Fin.cons v (Fin.tail r))) :=
        (hD.iteratedFDeriv_succ_apply_left' (m := Fin.cons (r 0) (Fin.cons v (Fin.tail r)))).symm
      _ = _ := swap_front hU hf hx n (r 0) v (Fin.tail r)

theorem iteratedFDeriv_direction {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : E} (hx : x ∈ U) (v : E) (m : ℕ) :
    iteratedFDeriv ℝ m (fun z => fderiv ℝ f z v) x=
      fderiv ℝ (iteratedFDeriv ℝ m f) x v := by
  let L := ContinuousLinearMap.apply ℝ F v
  have hDf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)
  have hm : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)
  have hPost := L.iteratedFDeriv_comp_left hDf hm
  change iteratedFDeriv ℝ m (L ∘ fderiv ℝ f) x=_
  rw [hPost]
  ext r
  change (iteratedFDeriv ℝ m (fderiv ℝ f) x r) v = _
  have hRight := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := x) (Fin.snoc r v)
  simpa only [Fin.init_snoc,Fin.snoc_last,iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons] using
    hRight.symm.trans (snoc_eq_cons hU hf m hx r v)
end EulerLean.DirectionalSpatialDerivative
