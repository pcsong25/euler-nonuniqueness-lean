import EulerLean.Vortex.SourceArcFieldLipschitz

/-!
# The SAME fixed rotated isolated arc solves the centered point equation

Source PDF pp.60--61, Lemma5.8. Existing genuine isolated-orbit jets and
central-pair identities give the original four-point field equation.
ONE fixed common rotation preserves that actual equation and free domain.
Both the actual central configuration and its point-field velocity have
zero arithmetic mean, BEFORE the literal centered field is identified.

The fixed-angle arc wrapper derives closed continuity and true reference
jets on the original fixed arc. Arc-set membership is the literal witness
(t,theta) with theta in [0,2*pi], not a chosen phase or circle-surjectivity
argument. No replacement orbit, dynamic phase adjustment, actual Euler
closeness, trajectory comparison, tube nonexit or crossing is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceArcCenteredReference
open Set ConfigurationField

/-- A single fixed common rotation of the ORIGINAL isolated orbit. -/
def reference (q : Circle) (u : ℝ→VortexState) (t : ℝ) : Configuration :=
  RotationNormalization.rotateConfiguration q (centralState (u t).1 (u t).2)

private theorem rotate_central (q : Circle) (z w : Plane) :
    RotationNormalization.rotateConfiguration q (centralState z w)=
      centralState (rotation q z) (rotation q w) := by
  funext i
  fin_cases i
  · change rotation q (centralState z w 0)=centralState (rotation q z) (rotation q w) 0
    rw [centralState_zero,centralState_zero]
  · change rotation q (centralState z w 1)=centralState (rotation q z) (rotation q w) 1
    rw [centralState_one,centralState_one,map_neg]
  · change rotation q (centralState z w 2)=centralState (rotation q z) (rotation q w) 2
    rw [centralState_two,centralState_two]
  · change rotation q (centralState z w 3)=centralState (rotation q z) (rotation q w) 3
    rw [centralState_three,centralState_three,map_neg]

theorem properties (q : Circle) {u : ℝ→VortexState} {t : ℝ}
    (hu : HasDerivAt u (isolatedField (u t)) t)
    (hfree : u t∈EulerLean.Vortex.collisionFree) :
    reference q u t∈ConfigurationField.collisionFree ∧
      SourceRigidResidual.mean (reference q u t)=0 ∧
      HasDerivAt (reference q u)
        (SourceArcFieldLipschitz.centeredField (reference q u t)) t := by
  have hBase := proposition22_central_pairs hu hfree
  have hJet : HasDerivAt (reference q u) (field (reference q u t)) t :=
    RotationNormalization.hasDerivAt_rotateConfiguration q hBase.2.1
  have hMean : SourceRigidResidual.mean (reference q u t)=0 := by
    dsimp only [reference]
    rw [rotate_central]
    exact CenteredGeometry.points_centroid 0 _ _
  have hMeanField : SourceRigidResidual.mean (field (reference q u t))=0 := by
    dsimp only [reference]
    rw [RotationNormalization.field_rotation,field_central,rotate_central]
    exact CenteredGeometry.points_centroid 0 _ _
  have hRate : SourceArcFieldLipschitz.centeredField (reference q u t)=field (reference q u t) := by
    funext i
    simp only [SourceArcFieldLipschitz.centeredField,hMeanField,sub_zero]
  exact ⟨RotationNormalization.configuration_collisionFree_rotation q hBase.1,
    hMean,hJet.congr_deriv hRate.symm⟩

theorem arc_properties {Tplus a : ℝ} (_hT : 0≤Tplus) (ha : a<0) (u : ℝ→VortexState)
    (hu : ∀ t∈Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Ioi a, u t∈EulerLean.Vortex.collisionFree)
    (θ : ℝ) (hθ : θ∈Icc (0 : ℝ) (2*Real.pi)) :
    let Y := reference (Circle.exp θ) u
    ContinuousOn Y (Icc (0 : ℝ) Tplus) ∧
      ∀ t∈Icc (0 : ℝ) Tplus,
        Y t∈SourceArcSetGeometry.arcSet Tplus (fun s => centralState (u s).1 (u s).2) ∧
        Y t∈ConfigurationField.collisionFree ∧ SourceRigidResidual.mean (Y t)=0 ∧
        HasDerivAt Y (SourceArcFieldLipschitz.centeredField (Y t)) t := by
  have hActual (t : ℝ) (ht : t∈Icc (0 : ℝ) Tplus) :=
    properties (Circle.exp θ) (hu t (ha.trans_le ht.1)) (hfree t (ha.trans_le ht.1))
  refine ⟨fun t ht => (hActual t ht).2.2.continuousAt.continuousWithinAt,?_⟩
  intro t ht
  exact ⟨⟨t,ht,θ,hθ,rfl⟩,hActual t ht⟩

end EulerLean.Vortex.SourceArcCenteredReference
