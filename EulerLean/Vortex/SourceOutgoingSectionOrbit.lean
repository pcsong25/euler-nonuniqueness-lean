import EulerLean.Vortex.SourceOutgoingSectionRotation
import EulerLean.Vortex.SourceArcCenteredReference

/-!
# The same fixed outgoing orbit after the genuine section time shift

Source PDF18,60--61. Both isolated trajectories are ALREADY supplied.
The actual section invariants construct the unique labeled rotation;
the existing genuine isolated-field uniqueness then identifies the time
shift on the whole common open time domain. No orbit is selected again.
The associated central reference has the literal product rotation.

This does not rotate physical patch data, assign invariants to deformed
patch centroids, replace the fixed full-Proposition2.4 witness, identify
an asymptotic direction with a chart angle, or prove actual entry errors.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingSectionOrbit
open Set Intrinsic RotationNormalization ConfigurationField

theorem exists_shift_rotation {aOut aIn Ta : ℝ}
    (haOut : aOut<0) (haIn : aIn<0) (hTa : 0≤Ta)
    (uOut vIn : ℝ→VortexState)
    (hOut : ∀s∈Ioi aOut,uOut s∈collisionFree ∧ HasDerivAt uOut (isolatedField (uOut s)) s)
    (hIn : ∀s∈Ioi aIn,vIn s∈collisionFree ∧ HasDerivAt vIn (isolatedField (vIn s)) s)
    (hAIn : A (vIn Ta).1 (vIn Ta).2=1) (hAOut : A (uOut 0).1 (uOut 0).2=1)
    (hVIn : ActualSaddle.V (vIn Ta).1 (vIn Ta).2=0)
    (hVOut : ActualSaddle.V (uOut 0).1 (uOut 0).2=0)
    (hCIn : 0<C (vIn Ta).1 (vIn Ta).2) (hCOut : 0<C (uOut 0).1 (uOut 0).2)
    (hR : R (vIn Ta).1 (vIn Ta).2=R (uOut 0).1 (uOut 0).2) :
    ∃ q : Circle, (q:Plane)=(vIn Ta).1/(uOut 0).1 ∧
      rotateState q (uOut 0)=vIn Ta ∧
      (∀p:Circle,rotateState p (uOut 0)=vIn Ta→p=q) ∧
      ∀s∈Ioi (max aOut (aIn-Ta)),vIn (Ta+s)=rotateState q (uOut s) := by
  have hTaIn : Ta∈Ioi aIn := haIn.trans_le hTa
  obtain ⟨q,hq,hSection,hUnique⟩ := SourceOutgoingSectionRotation.exists_rotation
    (hIn Ta hTaIn).1 (hOut 0 haOut).1 hAIn hAOut hVIn hVOut hCIn hCOut hR
  refine ⟨q,hq,hSection,hUnique,?_⟩
  let α := max aOut (aIn-Ta)
  have hα : α<0 := max_lt_iff.mpr ⟨haOut,(sub_le_self _ hTa).trans_lt haIn⟩
  have hOutTime {s:ℝ} (hs:s∈Ioi α) : s∈Ioi aOut :=
    (le_max_left aOut (aIn-Ta)).trans_lt hs
  have hInTime {s:ℝ} (hs:s∈Ioi α) : Ta+s∈Ioi aIn := by
    have hh : aIn-Ta<s := (le_max_right _ _).trans_lt hs
    change aIn<Ta+s
    linarith only [hh]
  have hShift (s:ℝ) (hs:s∈Ioi α) :
      HasDerivAt (fun t=>vIn (Ta+t)) (isolatedField (vIn (Ta+s))) s := by
    have hh := (hIn (Ta+s) (hInTime hs)).2.scomp s ((hasDerivAt_id s).const_add Ta)
    simpa only [Function.comp_def,id_eq,one_smul] using hh
  have hRotate (s:ℝ) (hs:s∈Ioi α) :
      HasDerivAt (rotateOrbit q uOut) (isolatedField (rotateOrbit q uOut s)) s :=
    hasDerivAt_rotateOrbit q (hOut s (hOutTime hs)).2
  have hEq := GlobalOutgoing.solution_eqOn (s:=Ioi α) (t₀:=0)
    isOpen_Ioi isPreconnected_Ioi hα hShift hRotate
    (fun s hs=>(hIn (Ta+s) (hInTime hs)).1)
    (by simpa only [add_zero,rotateOrbit] using hSection.symm)
  exact fun s hs=>hEq hs

theorem reference_at_section {uOut vIn : ℝ→VortexState} {Ta:ℝ} {q:Circle}
    (hSection : rotateState q (uOut 0)=vIn Ta) (qEntry:Circle) :
    SourceArcCenteredReference.reference qEntry vIn Ta=
      SourceArcCenteredReference.reference (qEntry*q) uOut 0 := by
  change rotateConfiguration qEntry (centralState (vIn Ta).1 (vIn Ta).2)=
    rotateConfiguration (qEntry*q) (centralState (uOut 0).1 (uOut 0).2)
  rw [←hSection]
  apply funext
  refine Fin.forall_fin_succ.mpr ⟨?_,Fin.forall_fin_succ.mpr
    ⟨?_,Fin.forall_fin_two.mpr ⟨?_,?_⟩⟩⟩ <;>
    simp [rotateConfiguration,rotateState,centralState_zero,centralState_one,
      centralState_two,centralState_three,rotation_apply]

end EulerLean.Vortex.SourceOutgoingSectionOrbit
