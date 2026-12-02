import EulerLean.Foundation.TimeSpaceDerivative
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# One time derivative commutes with every actual spatial derivative

Iterate the genuine compact-interior FTC/spatial-integral argument.
Actual spatial smoothness and joint continuity of all actual spatial
derivatives of the first-time rate are explicit calculus inputs; there
is no second time derivative, joint time-infinity or assigned mixed jet.
The primary fixed currying isometries preserve the ACTUAL iterated
Frechet derivatives at every step. Callers must derive the spatial and
joint-continuity inputs from their original fields.

Source application: PDF pp.30--32, the material half of (4.5).
-/

noncomputable section
namespace EulerLean.TimeSpaceIteratedDerivative
open Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem hasDerivAt_iteratedFDeriv {U : Set E} (hU : IsOpen U) {a b : ℝ}
    {f R : ℝ → E → F}
    (hTime : ∀ t ∈ Ioo a b, ∀ x ∈ U, HasDerivAt (fun s => f s x) (R t x) t)
    (hF : ∀ t ∈ Ioo a b, ContDiffOn ℝ (⊤ : ℕ∞) (f t) U)
    (hR : ∀ t ∈ Ioo a b, ContDiffOn ℝ (⊤ : ℕ∞) (R t) U)
    (hRC : ∀ m : ℕ, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ m (R p.1) p.2)
      (Ioo a b ×ˢ U)) (m : ℕ) :
    ∀ t ∈ Ioo a b, ∀ x ∈ U, HasDerivAt (fun s => iteratedFDeriv ℝ m (f s) x)
      (iteratedFDeriv ℝ m (R t) x) t := by
  have hFD (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a b) (x : E) (hx : x ∈ U) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ n (f s)) x :=
    ((hF s hs).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (show (n : ℕ∞) < ⊤ from WithTop.coe_lt_top n))
  have hRD (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a b) (x : E) (hx : x ∈ U) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ n (R s)) x :=
    ((hR s hs).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (show (n : ℕ∞) < ⊤ from WithTop.coe_lt_top n))
  induction m with
  | zero =>
    intro t ht x hx
    have hd := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t (hTime t ht x hx)
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] using! hd
  | succ m ih =>
    intro t ht x hx
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F
    have hD : ContinuousOn
        (fun p : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ m (R p.1)) p.2) (Ioo a b ×ˢ U) := by
      simpa only [fderiv_iteratedFDeriv,Function.comp_apply,C] using!
        C.toContinuousLinearEquiv.toContinuousLinearMap.continuous.comp_continuousOn (hRC (m+1))
    have hd := TimeSpaceDerivative.hasDerivAt_fderiv hU (hRC m) hD ih (hFD m) (hRD m) ht hx
    have hh := C.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    simpa only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,C] using! hh

end EulerLean.TimeSpaceIteratedDerivative
