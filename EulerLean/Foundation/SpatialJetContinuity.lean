import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuity transfers for ORIGINAL actual spatial jets

For an arbitrary topological parameter, the PRIMARY zero and successor
recursions identify the original field and the actual derivative jets
with fixed currying LINEAR ISOMETRIES of actual spatial jets. These
unconditional function identities precede continuity transfer on ANY
set, including closed-time physical tubes. No smoothness, parameter/time
derivative, completeness, weighted surrogate or PDE jet is assumed.
Source PDF pp.30--32, the spatial continuity adapter for actual local
stream construction from already-derived original Euler-field jets.
-/

noncomputable section
namespace EulerLean.SpatialJetContinuity
open Set
variable {A E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal original field is the fixed zero-currying image of its actual zeroth jet. -/
theorem field_eq_zero_jet (f : A × E → F) :
    f=(continuousMultilinearCurryFin0 ℝ E F) ∘
      (fun p : A × E => iteratedFDeriv ℝ 0 (fun x => f (p.1,x)) p.2) := by
  funext p
  change f p=(continuousMultilinearCurryFin0 ℝ E F)
    (iteratedFDeriv ℝ 0 (fun x => f (p.1,x)) p.2)
  rw [iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]

/-- Primary right recursion gives the actual derivative jet by ONE fixed currying map. -/
theorem derivative_jet_eq_curry (f : A × E → F) (m : ℕ) :
    (fun p : A × E => iteratedFDeriv ℝ m (fderiv ℝ (fun x => f (p.1,x))) p.2)=
      (continuousMultilinearCurryRightEquiv' ℝ m E F) ∘
        (fun p : A × E => iteratedFDeriv ℝ (m+1) (fun x => f (p.1,x)) p.2) := by
  funext p
  have hh := congrArg (continuousMultilinearCurryRightEquiv' ℝ m E F)
    (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fun x => f (p.1,x)) (x := p.2) (n := m))
  simpa only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using hh.symm

variable [TopologicalSpace A]

/-- No spatial or parameter regularity beyond the actual zeroth-jet C0 input is required. -/
theorem continuousOn_of_zero_jet {S : Set (A × E)} {f : A × E → F}
    (h : ContinuousOn (fun p : A × E => iteratedFDeriv ℝ 0 (fun x => f (p.1,x)) p.2) S) :
    ContinuousOn f S := by
  rw [field_eq_zero_jet f]
  exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h

/-- Continuity of an actual successor jet gives continuity of the actual derivative jet. -/
theorem continuousOn_derivative_jet {S : Set (A × E)} {f : A × E → F} (m : ℕ)
    (h : ContinuousOn (fun p : A × E => iteratedFDeriv ℝ (m+1) (fun x => f (p.1,x)) p.2) S) :
    ContinuousOn (fun p : A × E => iteratedFDeriv ℝ m (fderiv ℝ (fun x => f (p.1,x))) p.2) S := by
  rw [derivative_jet_eq_curry f m]
  exact (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn h

/-- The actual spatial Frechet derivative is continuous, not a proxy first-order tensor. -/
theorem continuousOn_fderiv {S : Set (A × E)} {f : A × E → F}
    (h : ContinuousOn (fun p : A × E => iteratedFDeriv ℝ 1 (fun x => f (p.1,x)) p.2) S) :
    ContinuousOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2) S :=
  continuousOn_of_zero_jet (f := fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2)
    (continuousOn_derivative_jet (f := f) 0 h)

/-- Two genuine fixed currying transfers identify the literal original spatial Hessian. -/
theorem continuousOn_fderiv_fderiv {S : Set (A × E)} {f : A × E → F}
    (h : ContinuousOn (fun p : A × E => iteratedFDeriv ℝ 2 (fun x => f (p.1,x)) p.2) S) :
    ContinuousOn (fun p : A × E => fderiv ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2) S :=
  continuousOn_fderiv (f := fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2)
    (continuousOn_derivative_jet (f := f) 1 h)

/-- A proved all-order actual jet C0 family supplies the three ORIGINAL local-stream inputs. -/
theorem continuousOn_field_gradient_hessian {S : Set (A × E)} {f : A × E → F}
    (h : ∀ m : ℕ, ContinuousOn (fun p : A × E => iteratedFDeriv ℝ m (fun x => f (p.1,x)) p.2) S) :
    ContinuousOn f S ∧
      ContinuousOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2) S ∧
      ContinuousOn (fun p : A × E => fderiv ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2) S :=
  ⟨continuousOn_of_zero_jet (h 0),continuousOn_fderiv (h 1),continuousOn_fderiv_fderiv (h 2)⟩

end EulerLean.SpatialJetContinuity
