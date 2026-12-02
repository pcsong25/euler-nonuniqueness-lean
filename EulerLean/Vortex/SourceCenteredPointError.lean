import EulerLean.Vortex.SourceArcFieldLipschitz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Genuine centered configuration jets and the literal external remainder

Source PDF pp.60--61, Lemma5.8. A true four-component configuration jet
first gives the derivative of its ACTUAL arithmetic mean. Subtracting it
and using the exact translation invariance of the full signed point field
yields the original centered point equation with a literal remainder.
The constant external velocity cancels through the actual mean.

A spatial derivative bound on ONE genuine convex region containing ALL
four labels proves every needed external pair difference by the primary
mean-value theorem. Actual mean1Lipschitz then gives A*D+2*E. No pairwise
Lipschitz oracle, phase, prescribed centroid dynamics, PDE identity or
error bound is assigned; the input configuration jet is a genuine generic
HasDerivAt to be derived from original flow by the actual application.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceCenteredPointError
open ConfigurationField Set

/-- The literal source centered external velocity plus component error. -/
def remainder (V : Plane→Plane) (y e : Configuration) : Configuration :=
  fun i => V (y i)+e i-SourceRigidResidual.mean (fun j => V (y j)+e j)

theorem remainder_bound {A D E : ℝ} (hA : 0≤A) (hD : 0≤D) (hE : 0≤E)
    (V : Plane→Plane) (y e : Configuration) {U : Set Plane} (hU : Convex ℝ U)
    (hmem : ∀ i, y i∈U) (hV : ∀ x∈U, DifferentiableAt ℝ V x)
    (hDV : ∀ x∈U, ‖fderiv ℝ V x‖≤A)
    (hdiam : ∀ i j, ‖y i-y j‖≤D) (he : ∀ i, ‖e i‖≤E) :
    ‖remainder V y e‖≤A*D+2*E := by
  have hPair (i j : Fin 4) : ‖V (y j)-V (y i)‖≤A*D :=
    (hU.norm_image_sub_le_of_norm_fderiv_le hV hDV (hmem i) (hmem j)).trans
      (mul_le_mul_of_nonneg_left (hdiam j i) hA)
  have hNN : 0≤A*D+E := add_nonneg (mul_nonneg hA hD) hE
  apply (pi_norm_le_iff_of_nonneg (by linarith only [hNN,hE] : 0≤A*D+2*E)).mpr
  intro i
  have hNear : ‖(fun j => V (y j)+e j)-(fun _ : Fin 4 => V (y i))‖≤A*D+E := by
    apply (pi_norm_le_iff_of_nonneg hNN).mpr
    intro j
    change ‖V (y j)+e j-V (y i)‖≤A*D+E
    rw [show V (y j)+e j-V (y i)=(V (y j)-V (y i))+e j by abel]
    exact (norm_add_le _ _).trans (add_le_add (hPair i j) (he j))
  have hConst : SourceRigidResidual.mean (fun _ : Fin 4 => V (y i))=V (y i) := by
    unfold SourceRigidResidual.mean EulerLean.Vortex.centroid
    ring
  have hMean := (SourceArcFieldLipschitz.mean_difference_bound
    (fun j => V (y j)+e j) (fun _ : Fin 4 => V (y i))).trans hNear
  rw [hConst,norm_sub_rev] at hMean
  change ‖V (y i)+e i-SourceRigidResidual.mean (fun j => V (y j)+e j)‖≤_
  rw [show V (y i)+e i-SourceRigidResidual.mean (fun j => V (y j)+e j)=
    e i+(V (y i)-SourceRigidResidual.mean (fun j => V (y j)+e j)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (he i) hMean).trans_eq (by ring))

theorem hasDerivAt_centered {y : ℝ→Configuration} {t : ℝ}
    (V : Plane→Plane) (e : Configuration)
    (hy : HasDerivAt y (field (y t)+(fun i => V (y t i))+e) t) :
    HasDerivAt (fun s => fun i => y s i-SourceRigidResidual.mean (y s))
      (SourceArcFieldLipschitz.centeredField (fun i => y t i-SourceRigidResidual.mean (y t))+
        remainder V (y t) e) t := by
  let d := field (y t)+(fun i => V (y t i))+e
  have hRow (i : Fin 4) : HasDerivAt (fun s => y s i) (d i) t := hasDerivAt_pi.mp hy i
  have hMean : HasDerivAt (fun s => SourceRigidResidual.mean (y s))
      (SourceRigidResidual.mean d) t := by
    simpa only [SourceRigidResidual.mean,EulerLean.Vortex.centroid,Pi.add_apply] using!
      ((((hRow 0).add (hRow 1)).add (hRow 2)).add (hRow 3)).div_const (4 : Plane)
  have hTranslate : field (fun i => y t i-SourceRigidResidual.mean (y t))=field (y t) := by
    simpa only [sub_eq_neg_add] using
      OffsetErrors.field_translation (-SourceRigidResidual.mean (y t)) (y t)
  have hRate : SourceArcFieldLipschitz.centeredField
      (fun i => y t i-SourceRigidResidual.mean (y t))+remainder V (y t) e=
      fun i => d i-SourceRigidResidual.mean d := by
    funext i
    change field (fun j => y t j-SourceRigidResidual.mean (y t)) i-
      SourceRigidResidual.mean (field (fun j => y t j-SourceRigidResidual.mean (y t)))+
      remainder V (y t) e i= d i-SourceRigidResidual.mean d
    rw [hTranslate]
    simp only [remainder,d,Pi.add_apply,SourceRigidResidual.mean,EulerLean.Vortex.centroid]
    ring
  rw [hRate]
  exact hasDerivAt_pi.mpr (fun i => (hRow i).sub hMean)

end EulerLean.Vortex.SourceCenteredPointError
