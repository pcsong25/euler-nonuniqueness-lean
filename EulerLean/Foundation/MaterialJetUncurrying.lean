import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Exact uncurrying of the source spatial material jet

Source PDF pp.30--32, actual D^nu V rather than a gradient-jet proxy.
For arbitrary original V(t,x), the PRIMARY iterated derivative recursion
identifies its (m+1)-st actual spatial derivative GLOBALLY with one fixed
inverse currying linear ISOMETRY applied to D^m_x(gradient V).
The map depends only on m and the normed spaces, never on time or data.

Genuine continuous-linear composition transfers actual joint C1 on any
set. Genuine Frechet composition then identifies the actual material
Jacobian in direction (1,v); the primary isometry proves EXACT norm
equality, with no constant loss, chart change or weighted identification.
No additional temporal smoothness, derivative jet, PDE or completeness
hypothesis is introduced. This is a calculus adapter; source producers
must derive the input joint gradient-jet regularity independently.
-/

noncomputable section
namespace EulerLean.MaterialJetUncurrying
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_eq (V:ℝ×E→F) (m:ℕ):
    (fun p:ℝ×E=>iteratedFDeriv ℝ (m+1) (fun x=>V (p.1,x)) p.2)=
      (continuousMultilinearCurryRightEquiv' ℝ m E F).symm ∘
        (fun p:ℝ×E=>iteratedFDeriv ℝ m (fderiv ℝ (fun x=>V (p.1,x))) p.2):=by
  funext p
  exact iteratedFDeriv_succ_eq_comp_right

theorem contDiffOn_jet (V:ℝ×E→F) (m:ℕ) {S:Set (ℝ×E)}
    (hH:ContDiffOn ℝ 1
      (fun p:ℝ×E=>iteratedFDeriv ℝ m (fderiv ℝ (fun x=>V (p.1,x))) p.2) S):
    ContDiffOn ℝ 1 (fun p:ℝ×E=>iteratedFDeriv ℝ (m+1) (fun x=>V (p.1,x)) p.2) S:=by
  rw [jet_eq]
  exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hH

theorem norm_materialJacobian_eq (V:ℝ×E→F) (m:ℕ) (p:ℝ×E)
    (hH:DifferentiableAt ℝ
      (fun q:ℝ×E=>iteratedFDeriv ℝ m (fderiv ℝ (fun x=>V (q.1,x))) q.2) p) (v:E):
    ‖fderiv ℝ (fun q:ℝ×E=>iteratedFDeriv ℝ (m+1) (fun x=>V (q.1,x)) q.2) p (1,v)‖=
      ‖fderiv ℝ (fun q:ℝ×E=>iteratedFDeriv ℝ m (fderiv ℝ (fun x=>V (q.1,x))) q.2) p (1,v)‖:=by
  let I:=continuousMultilinearCurryRightEquiv' ℝ m E F
  let H:=fun q:ℝ×E=>iteratedFDeriv ℝ m (fderiv ℝ (fun x=>V (q.1,x))) q.2
  have hd:=I.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p hH.hasFDerivAt
  rw [jet_eq]
  change ‖(fderiv ℝ (I.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘ H) p) (1,v)‖=_
  rw [hd.fderiv,ContinuousLinearMap.comp_apply]
  exact I.symm.norm_map _

end EulerLean.MaterialJetUncurrying
