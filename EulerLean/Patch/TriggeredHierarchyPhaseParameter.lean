import EulerLean.Patch.TriggeredHierarchyInitialData

/-!
# One affine initial angle for the triggered hierarchy

Source PDF69, Proposition6.7 perturbed-data paragraph, and PDF18--19,
Proposition2.4 (2.20)--(2.25). The ONE physical top rotation is parametrized
by theta-in minus the quiet common initial angle minus pi/4. This is a
fixed affine homeomorphism of the original real parameter, not a choice
of a new orbit, Euler solution, moving phase or later-stage rotation.
For the actual quiet initial data the common angle is zero.

The receiver REFERENCE frame has angle theta-quiet+pi/4. It must not be
identified with the actual positive-axis argument for nonzero quiet U.
The proved complete moment covariance gives exactly theta-in in this
reference frame on a horizontal real center line. It transforms the
entire actual signed moment, including its remainder, before taking the
expanding projection. The original u, r, s and fourth-power distance
factor stay literal. No ODE or leading-moment approximation is needed.

The top initial axes are exactly those of the committed initial-data
producer at this affine parameter. Existing lower-disk equality and all
Euler-family outputs can be specialized at the same argument; there is
no duplicate family construction here. This is not an identification of
actual relative Euler forcing, a quiet-axis phase, or a positive crossing.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyPhaseParameter
open Vortex Vortex.ConfigurationField Vortex.SignedMoment Vortex.RemoteGradient
open Vortex.ReceiverCoefficient

/-- A fixed affine reindexing of the ONE original physical rotation. -/
def physicalAngle (θquiet : ℝ) : ℝ ≃ₜ ℝ :=
  (Homeomorph.subRight θquiet).trans (Homeomorph.subRight (Real.pi/4))

theorem physicalAngle_apply (θquiet θin : ℝ) :
    physicalAngle θquiet θin=θin-θquiet-Real.pi/4 := rfl

/-- The whole actual moment, including its remainder, has the prescribed
input phase in the receiver REFERENCE frame. -/
theorem receiver_actualMoment (u : ℝ→VortexState) (D r s θquiet θin : ℝ) (hD : D≠0) :
    isometryConjugate (rotation (Circle.exp (-(θquiet+Real.pi/4))))
      (thirdContraction (D : Plane) (actualMoment u r (physicalAngle θquiet θin) s))=
        (D^4)⁻¹ • B (actualMoment u r θin s) := by
  have hm (θ : ℝ) : actualMoment u r θ s=
      isometryConjugate (rotation (Circle.exp θ))
        (r • secondMoment (centralState (u (s/r)).1 (u (s/r)).2)) := by
    rw [actualMoment,secondMoment_isometry,isometryConjugate_smul]
  rw [hm,hm]
  have h := remote_receiver_phase D (physicalAngle θquiet θin)
    (θquiet+Real.pi/4) 0 hD (r • secondMoment (centralState (u (s/r)).1 (u (s/r)).2))
  have he : physicalAngle θquiet θin+(θquiet+Real.pi/4)-2*0=θin := by
    rw [mul_zero,sub_zero,physicalAngle_apply,sub_sub,sub_add_cancel]
  simpa only [he,Circle.exp_zero,rotation_apply,Circle.coe_one,one_mul] using h

/-- Advancing the receiver reference frame yields EXACTLY the already
proved forcing at theta-in, with the full real-distance factor. -/
theorem receiver_actualForcing (u : ℝ→VortexState) (D r s θquiet θin : ℝ) (hD : D≠0) :
    projection (isometryConjugate (rotation (Circle.exp (s-(θquiet+Real.pi/4))))
      (thirdContraction (D : Plane) (actualMoment u r (physicalAngle θquiet θin) s)))=
        (D^4)⁻¹ * actualForcing u r θin s := by
  rw [show s-(θquiet+Real.pi/4)=s+(-(θquiet+Real.pi/4)) by rw [sub_eq_add_neg],
    ←isometryConjugate_rotation_add,receiver_actualMoment u D r s θquiet θin hD,
    isometryConjugate_smul]
  simp only [projection,actualForcing,smul_apply,Complex.smul_re,smul_eq_mul]
  rw [mul_left_comm (Real.sqrt 2) ((D^4)⁻¹),←mul_add,mul_left_comm]

/-- The fixed affine angle is the literal rotation of the top initial axes;
there is no new outgoing orbit or phase selected at a later time. -/
theorem initial_top_axes {q L B : ℝ} {N : ℕ}
    (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) (v : VortexState)
    (θquiet θin : ℝ) :
    (CenteredChart.axesCLM (fun i => (Scales.d q L N)⁻¹ •
      TriggeredHierarchyInitialData.centers q L B p v (physicalAngle θquiet θin) (Fin.last N,i))).1=
        (rotation (Circle.exp (θin-θquiet-Real.pi/4)) v.1,
          rotation (Circle.exp (θin-θquiet-Real.pi/4)) v.2) :=
  TriggeredHierarchyInitialData.top_axes p v (physicalAngle θquiet θin)

end EulerLean.Patch.TriggeredHierarchyPhaseParameter
