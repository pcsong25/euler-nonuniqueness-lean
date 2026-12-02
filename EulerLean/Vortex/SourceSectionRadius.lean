import EulerLean.Vortex.CenteredChart
import EulerLean.Vortex.SourceArcFieldLipschitz
import EulerLean.Vortex.RotationNormalization

/-!
# The literal outgoing radius on actual labeled configurations

Source pp.35--36,60--61: the section is R=Rout, with
R=2*norm(z)*norm(w) on the actual two labeled half separations.
It is invariant under common translation and rotation, is globally C0,
and is genuinely spatially smooth on the original noncollision domain.
Its actual differential applied to the literal centered four-point field
is continuous there. No section crossing, positive margin, phase choice,
Euler derivative or substituted squared-radius section is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSectionRadius
open ConfigurationField Set

def radius (y : Configuration) : ℝ :=
  Intrinsic.R ((y 0-y 1)/2) ((y 2-y 3)/2)

def rate (y : Configuration) : ℝ :=
  fderiv ℝ radius y (SourceArcFieldLipschitz.centeredField y)

theorem radius_eq_axes (y : Configuration) :
    radius y=Intrinsic.R (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM y).1.2 := rfl

theorem radius_central (z w : Plane) : radius (centralState z w)=Intrinsic.R z w := by
  unfold radius centralState
  rw [CenteredGeometry.points_positive_half_separation,CenteredGeometry.points_negative_half_separation]

theorem radius_translation (c : Plane) (y : Configuration) :
    radius (fun i=>c+y i)=radius y := by
  simp only [radius,add_sub_add_left_eq_sub]

theorem radius_rotation (q : Circle) (y : Configuration) :
    radius (RotationNormalization.rotateConfiguration q y)=radius y := by
  have hHalf (z w : Plane) : (rotation q z-rotation q w)/2=rotation q ((z-w)/2):=by
    simp only [rotation_apply]
    ring
  change Intrinsic.R ((rotation q (y 0)-rotation q (y 1))/2)
    ((rotation q (y 2)-rotation q (y 3))/2)=radius y
  rw [hHalf,hHalf,RotationNormalization.R_rotation]
  rfl

theorem continuous_radius : Continuous radius := by
  unfold radius Intrinsic.R
  fun_prop

theorem contDiffAt_radius {y : Configuration} (hy : y∈ConfigurationField.collisionFree) :
    ContDiffAt ℝ (⊤:ℕ∞) radius y := by
  have hz : ContDiffAt ℝ (⊤:ℕ∞) (fun x:Configuration=>(x 0-x 1)/2) y:=
    ((contDiffAt_apply ℝ Plane 0 y).sub (contDiffAt_apply ℝ Plane 1 y)).div_const 2
  have hw : ContDiffAt ℝ (⊤:ℕ∞) (fun x:Configuration=>(x 2-x 3)/2) y:=
    ((contDiffAt_apply ℝ Plane 2 y).sub (contDiffAt_apply ℝ Plane 3 y)).div_const 2
  have hz0 : (y 0-y 1)/2≠0:=div_ne_zero (sub_ne_zero.mpr (hy 0 1 (by decide))) (by norm_num)
  have hw0 : (y 2-y 3)/2≠0:=div_ne_zero (sub_ne_zero.mpr (hy 2 3 (by decide))) (by norm_num)
  exact (contDiffAt_const.mul (hz.norm ℂ hz0)).mul (hw.norm ℂ hw0)

theorem continuousOn_rate : ContinuousOn rate ConfigurationField.collisionFree := by
  have hRad : ContDiffOn ℝ (⊤:ℕ∞) radius ConfigurationField.collisionFree:=
    fun _ hy=>(contDiffAt_radius hy).contDiffWithinAt
  have hD := hRad.continuousOn_fderiv_of_isOpen ConfigurationField.collisionFree_isOpen (by simp)
  have hMean : Continuous SourceRigidResidual.mean:=by
    unfold SourceRigidResidual.mean EulerLean.Vortex.centroid
    fun_prop
  have hField := field_contDiffOn.continuousOn
  have hCentered : ContinuousOn SourceArcFieldLipschitz.centeredField ConfigurationField.collisionFree:=
    continuousOn_pi.mpr (fun i=>((continuous_apply i).comp_continuousOn hField).sub
      (hMean.comp_continuousOn hField))
  exact hD.clm_apply hCentered

end EulerLean.Vortex.SourceSectionRadius
