import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Continuity of the ORIGINAL spatial derivatives of products

A topological parameter need not be differentiable. Genuine spatial
first/second differentiability and continuity of the actual derivatives
are preserved by the scalar product rule. The actual first derivative
identity holds before continuity transfer; the Hessian uses that identity
on a genuine spatial neighborhood before differentiating it again.

Source PDF pp.30--32 and86: this is the calculus needed for actual
compact stream cutoffs without inventing time derivatives or joint
spacetime smoothness. No PDE, derivative bound or surrogate jet is assumed.
-/

noncomputable section
namespace EulerLean.SpatialDerivativeProduct
open Set Filter
open scoped Topology
variable {A E F : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual open-set equality identifies the actual spatial derivatives. -/
theorem fderiv_eqOn_of_eqOn_open {S : Set (A × E)} (hS : IsOpen S)
    {f g : A × E → F} (he : EqOn f g S) :
    EqOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2)
      (fun p : A × E => fderiv ℝ (fun x => g (p.1,x)) p.2) S := by
  intro p hp
  have hh : (fun x => f (p.1,x)) =ᶠ[𝓝 p.2] fun x => g (p.1,x) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hS.mem_nhds hp)] with x hx
    exact he hx
  exact hh.fderiv_eq

/-- The genuine spatial restriction of a smooth joint field is smooth. -/
theorem contDiff_spatial_fderiv {g : ℝ × E → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => fderiv ℝ (fun x => g (p.1,x)) p.2) := by
  let J : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hc := (contDiff_infty_iff_fderiv.mp hg).2.clm_comp (contDiff_const (c := J))
  convert hc using 1
  funext p
  exact ((hg.differentiable (by simp) p).hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

theorem continuousOn_fderiv_smul {S : Set (A × E)} {f : A × E → ℝ} {g : A × E → F}
    (hf : ∀ p ∈ S, DifferentiableAt ℝ (fun x => f (p.1,x)) p.2)
    (hg : ∀ p ∈ S, DifferentiableAt ℝ (fun x => g (p.1,x)) p.2)
    (hCf : ContinuousOn f S) (hCg : ContinuousOn g S)
    (hDf : ContinuousOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2) S)
    (hDg : ContinuousOn (fun p : A × E => fderiv ℝ (fun x => g (p.1,x)) p.2) S) :
    ContinuousOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x) • g (p.1,x)) p.2) S := by
  have hR : ContinuousOn (fun p : A × E =>
      (fderiv ℝ (fun x => f (p.1,x)) p.2).smulRight (g p)) S :=
    ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp_continuousOn hDf).clm_apply hCg
  apply ((hCf.smul hDg).add hR).congr
  intro p hp
  exact fderiv_fun_smul (hf p hp) (hg p hp)

theorem continuousOn_fderiv_mul {S : Set (A × E)} {f g : A × E → ℝ}
    (hf : ∀ p ∈ S, DifferentiableAt ℝ (fun x => f (p.1,x)) p.2)
    (hg : ∀ p ∈ S, DifferentiableAt ℝ (fun x => g (p.1,x)) p.2)
    (hCf : ContinuousOn f S) (hCg : ContinuousOn g S)
    (hDf : ContinuousOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2) S)
    (hDg : ContinuousOn (fun p : A × E => fderiv ℝ (fun x => g (p.1,x)) p.2) S) :
    ContinuousOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x) * g (p.1,x)) p.2) S := by
  apply ((hCf.smul hDg).add (hCg.smul hDf)).congr
  intro p hp
  exact fderiv_fun_mul (hf p hp) (hg p hp)

theorem continuousOn_hessian_mul {S : Set (A × E)} (hS : IsOpen S) {f g : A × E → ℝ}
    (hf : ∀ p ∈ S, DifferentiableAt ℝ (fun x => f (p.1,x)) p.2)
    (hg : ∀ p ∈ S, DifferentiableAt ℝ (fun x => g (p.1,x)) p.2)
    (hdf : ∀ p ∈ S, DifferentiableAt ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2)
    (hdg : ∀ p ∈ S, DifferentiableAt ℝ (fderiv ℝ (fun x => g (p.1,x))) p.2)
    (hCf : ContinuousOn f S) (hCg : ContinuousOn g S)
    (hDf : ContinuousOn (fun p : A × E => fderiv ℝ (fun x => f (p.1,x)) p.2) S)
    (hDg : ContinuousOn (fun p : A × E => fderiv ℝ (fun x => g (p.1,x)) p.2) S)
    (hHf : ContinuousOn (fun p : A × E => fderiv ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2) S)
    (hHg : ContinuousOn (fun p : A × E => fderiv ℝ (fderiv ℝ (fun x => g (p.1,x))) p.2) S) :
    ContinuousOn (fun p : A × E =>
      fderiv ℝ (fderiv ℝ (fun x => f (p.1,x)*g (p.1,x))) p.2) S := by
  have h₁ := continuousOn_fderiv_smul hf hdg hCf hDg hDf hHg
  have h₂ := continuousOn_fderiv_smul hg hdf hCg hDf hDg hHf
  apply (h₁.add h₂).congr
  intro p hp
  have he : fderiv ℝ (fun x => f (p.1,x)*g (p.1,x)) =ᶠ[𝓝 p.2]
      fun x => f (p.1,x) • fderiv ℝ (fun y => g (p.1,y)) x +
        g (p.1,x) • fderiv ℝ (fun y => f (p.1,y)) x := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hS.mem_nhds hp)] with x hx
    exact fderiv_fun_mul (hf (p.1,x) hx) (hg (p.1,x) hx)
  exact he.fderiv_eq.trans
    (fderiv_fun_add ((hf p hp).smul (hdg p hp)) ((hg p hp).smul (hdf p hp)))

end EulerLean.SpatialDerivativeProduct
