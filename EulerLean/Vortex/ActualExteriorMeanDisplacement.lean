import EulerLean.Vortex.SourceArcCenteredReference
import EulerLean.Vortex.GeneralPairs

/-! Source43--44: the original exterior origin and unsigned mean need not
coincide. The SAME two midpoint errors control their actual displacement.
This finite geometry does not change a moment origin or observation pole. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ActualExteriorMeanDisplacement
open ConfigurationField GeneralPairs

private theorem midpoint_mean_error (y z:Configuration) (b:Plane):
    SourceRigidResidual.mean y-b-SourceRigidResidual.mean z=
      ((m₁ y-b-m₁ z)+(m₂ y-b-m₂ z))/2 ∧
    ‖SourceRigidResidual.mean y-b-SourceRigidResidual.mean z‖≤
      (‖m₁ y-b-m₁ z‖+‖m₂ y-b-m₂ z‖)/2:=by
  have hEq:SourceRigidResidual.mean y-b-SourceRigidResidual.mean z=
      ((m₁ y-b-m₁ z)+(m₂ y-b-m₂ z))/2:=by
    dsimp only [SourceRigidResidual.mean,centroid,m₁,m₂]
    ring
  refine ⟨hEq,?_⟩
  calc
    _=‖(m₁ y-b-m₁ z)+(m₂ y-b-m₂ z)‖/2:=by rw [hEq,norm_div];norm_num
    _≤_:=div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

theorem reference_mean_displacement (y:Configuration) (b:Plane)
    (q:Circle) {u:ℝ→VortexState} {t:ℝ}
    (hu:HasDerivAt u (isolatedField (u t)) t) (hfree:u t∈collisionFree):
    let z:=SourceArcCenteredReference.reference q u t
    let Em:=‖m₁ y-b-m₁ z‖+‖m₂ y-b-m₂ z‖
    SourceRigidResidual.mean z=0 ∧
    SourceRigidResidual.mean y-b=((m₁ y-b-m₁ z)+(m₂ y-b-m₂ z))/2 ∧
    ‖SourceRigidResidual.mean y-b‖≤Em/2 ∧
    ∀σ:ℝ,‖σ • (SourceRigidResidual.mean y-b)‖≤|σ| *Em/2:=by
  dsimp only
  let z:=SourceArcCenteredReference.reference q u t
  have hz:SourceRigidResidual.mean z=0:=(SourceArcCenteredReference.properties q hu hfree).2.1
  have h:=(midpoint_mean_error y z b)
  rw [hz,sub_zero] at h
  refine ⟨hz,h.1,h.2,?_⟩
  intro σ
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h.2 (abs_nonneg σ)).trans_eq (by ring)

end EulerLean.Vortex.ActualExteriorMeanDisplacement
