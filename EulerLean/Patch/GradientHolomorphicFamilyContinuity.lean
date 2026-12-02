import EulerLean.Foundation.HolomorphicFamilyContinuity
import EulerLean.Patch.ExteriorMaterialAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual gradient jets of a family with holomorphic conjugate velocity

Each original velocity has holomorphic conjugate on a COMMON open spatial
domain. Its actual real gradient is jointly continuous. Complex derivative
restriction and actual derivative uniqueness identify that ORIGINAL real
gradient with the fixed real conjugate-operator image of the derivative of
the holomorphic conjugate. Evaluation at 1 recovers that actual coefficient,
so its joint continuity is derived from the original gradient.

The proved holomorphic-family continuity theorem and primary fixed-linear
postcomposition then give actual per-parameter spatial C-infinity and
joint continuity of EVERY literal real spatial gradient derivative.
There is no supplied gradient jet, coefficient analyticity, velocity
parameter continuity, time derivative, higher mixed jet or Cauchy bound.

This is the qualitative spatial-regularity consumer for off-source fields
in source PDF pp.30--32, (4.5). Actual callers must derive the conjugate
holomorphy and original-gradient continuity from their physical fields.
No joint time-infinity, endpoint jet or complete source estimate is claimed.
-/

noncomputable section
namespace EulerLean.Patch.GradientHolomorphicFamilyContinuity
open Set Filter ExteriorMaterialAnalytic KernelSecondOperator KernelGradient
open scoped Topology

variable {A : Type*} [TopologicalSpace A]

/-- The derivative of the ORIGINAL conjugated velocity, not an assigned coefficient. -/
def coefficient (V : A → Plane → Plane) (a : A) (x : Plane) : Plane :=
  deriv (fun z : Plane => star (V a z)) x

/-- Genuine derivative identification precedes all higher spatial regularity. -/
theorem continuous_spatial_derivatives {U : Set Plane} (hU : IsOpen U)
    (V : A → Plane → Plane)
    (hHol : ∀ a, DifferentiableOn ℂ (fun x : Plane => star (V a x)) U)
    (hG : ContinuousOn (fun p : A × Plane => fderiv ℝ (V p.1) p.2) (univ ×ˢ U)) :
    (∀ a, ∀ x ∈ U, fderiv ℝ (V a) x=conjugateOperator (coefficient V a x)) ∧
      ContinuousOn (fun p : A × Plane => coefficient V p.1 p.2) (univ ×ˢ U) ∧
      (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (V a) x) U) ∧
      ∀ n : ℕ, ContinuousOn (fun p : A × Plane =>
        iteratedFDeriv ℝ n (fun x => fderiv ℝ (V p.1) x) p.2) (univ ×ˢ U) := by
  have hRep (a : A) (x : Plane) (hx : x ∈ U) :
      fderiv ℝ (V a) x=conjugateOperator (coefficient V a x) := by
    have hd := ((hHol a).differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hr := hd.hasFDerivAt.restrictScalars ℝ
    have hh := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hr
    have hV : HasFDerivAt (V a)
        (Complex.conjCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (coefficient V a x)).restrictScalars ℝ)) x := by
      simpa [Function.comp_def,coefficient] using hh
    rw [hV.fderiv]
    ext z
    simp [coefficient,conjugateOperator,antiLinearMap_apply,antiLinear_apply]
    ring
  have hInverse (z : Plane) : star (conjugateOperator z (1 : Plane))=z := by
    simp [conjugateOperator,antiLinearMap_apply,antiLinear_apply]
  have hCoefC : ContinuousOn (fun p : A × Plane => coefficient V p.1 p.2) (univ ×ˢ U) := by
    have hh := (hG.clm_apply (continuousOn_const (c := (1 : Plane)))).star
    apply hh.congr
    intro p hp
    change coefficient V p.1 p.2=star (fderiv ℝ (V p.1) p.2 (1 : Plane))
    rw [hRep p.1 p.2 hp.2,hInverse]
  have hCoefHol (a : A) : DifferentiableOn ℂ (coefficient V a) U :=
    (hHol a).deriv hU
  have hCoefSmooth (a : A) : ContDiffOn ℝ (⊤ : ℕ∞) (coefficient V a) U :=
    ((hCoefHol a).contDiffOn hU).restrict_scalars ℝ
  have hSmooth (a : A) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (V a) x) U :=
    (conjugateOperator.contDiff.comp_contDiffOn (hCoefSmooth a)).congr (fun x hx => hRep a x hx)
  refine ⟨hRep,hCoefC,hSmooth,?_⟩
  intro n
  have hCoefs := HolomorphicFamilyContinuity.continuousOn_iteratedFDeriv_real hU hCoefC hCoefHol n
  have hPost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => Plane)
    Plane (Plane →L[ℝ] Plane)) conjugateOperator).continuous.comp_continuousOn hCoefs
  apply hPost.congr
  intro p hp
  have hEq : (fun x => fderiv ℝ (V p.1) x) =ᶠ[𝓝 p.2]
      conjugateOperator ∘ coefficient V p.1 := by
    filter_upwards [hU.mem_nhds hp.2] with x hx
    exact hRep p.1 x hx
  change iteratedFDeriv ℝ n (fun x => fderiv ℝ (V p.1) x) p.2=
    conjugateOperator.compContinuousMultilinearMap (iteratedFDeriv ℝ n (coefficient V p.1) p.2)
  rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact conjugateOperator.iteratedFDeriv_comp_left ((hCoefSmooth p.1).contDiffAt (hU.mem_nhds hp.2))
    (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))

end EulerLean.Patch.GradientHolomorphicFamilyContinuity
