import EulerLean.Patch.Definition41
import EulerLean.Vortex.SourceOutgoingSectionOrbit

/-! The original isolated reference at the outgoing section. A single
rotation sends its asymptotic direction to one. Undoing this normalization
recovers the original matched rotation on the entire shifted orbit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingPairReference
open Set MeasureTheory Vortex ConfigurationField RotationNormalization
open BootstrapRegimeGeometry Definition41

def NormalizedOrbit (K a : ℝ) (u : ℝ→VortexState) : Prop :=
  a<0 ∧ (∀s∈Ioi a,u s∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u s)) s) ∧
    Intrinsic.A (u 0).1 (u 0).2=1 ∧ ActualSaddle.V (u 0).1 (u 0).2=0 ∧
    0<ActualSaddle.U (u 0).1 (u 0).2 ∧ 0<Intrinsic.C (u 0).1 (u 0).2 ∧
    Intrinsic.R (u 0).1 (u 0).2=8*K^2 ∧ OutgoingAsymptotics.outDirection u=1

def normalizedShift (r : Reference) : ℝ→VortexState :=
  rotateOrbit r.baseDirection⁻¹ (fun s=>r.orbit (r.Ta+s))

theorem normalized_shift {C : Constants} {r : Reference} (hr:r.valid C) (hK:16≤C.Kout) :
    NormalizedOrbit C.Kout (-r.Ta) (normalizedShift r) := by
  obtain ⟨_,hext,hTa,_,_,_,hIn,hSec,_,_,hDir,_⟩:=hr
  let w:=fun s=>r.orbit (r.Ta+s)
  have ht (s:ℝ) (hs:s∈Ioi (-r.Ta)):r.Ta+s∈Ioi (-r.extension):=by
    change -r.Ta<s at hs
    change -r.extension<r.Ta+s
    linarith only [hs,hext]
  have hFree (s:ℝ) (hs:s∈Ioi (-r.Ta)):w s∈Vortex.collisionFree:=(hIn.2.1 _ (ht s hs)).1
  have hJet (s:ℝ) (hs:s∈Ioi (-r.Ta)):HasDerivAt w (isolatedField (w s)) s:=by
    have ha:HasDerivAt (fun v:ℝ=>r.Ta+v) 1 s:=(hasDerivAt_id s).const_add r.Ta
    simpa only [w,Function.comp_def,one_smul] using (hIn.2.1 _ (ht s hs)).2.1.scomp s ha
  have h0:=hIn.2.1 r.Ta ((neg_lt_zero.mpr hext).trans hTa)
  have hSec':Intrinsic.R (w 0).1 (w 0).2=8*C.Kout^2:=by
    rw [←SourceSectionRadius.radius_central]
    simpa only [w,add_zero,Reference.config,Constants.Rout] using hSec
  have hA:Intrinsic.A (w 0).1 (w 0).2=1:=by simpa only [w,add_zero] using h0.2.2.1
  have hV:ActualSaddle.V (w 0).1 (w 0).2=0:=by simpa only [w,add_zero] using h0.2.2.2.1
  have hU:0<ActualSaddle.U (w 0).1 (w 0).2:=by simpa only [w,add_zero] using h0.2.2.2.2.1
  have hC:0<Intrinsic.C (w 0).1 (w 0).2:=by simpa only [w,add_zero] using h0.2.2.2.2.2.2.1
  have hint:=(OutgoingAsymptotics.vector_asymptotics (neg_lt_zero.mpr hTa) hK hJet hFree hA hV hU hC hSec').1
  change NormalizedOrbit C.Kout (-r.Ta) (rotateOrbit r.baseDirection⁻¹ w)
  refine ⟨neg_lt_zero.mpr hTa,fun s hs=>⟨collisionFree_rotation _ (hFree s hs),
    hasDerivAt_rotateOrbit _ (hJet s hs)⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa only [rotateOrbit,rotateState,A_rotation] using hA
  · simpa only [rotateOrbit,rotateState,V_rotation] using hV
  · simpa only [rotateOrbit,rotateState,U_rotation] using hU
  · simpa only [rotateOrbit,rotateState,C_rotation] using hC
  · simpa only [rotateOrbit,rotateState,R_rotation] using hSec'
  · rw [outDirection_rotation _ w hint,show OutgoingAsymptotics.outDirection w=(r.baseDirection:Plane) from hDir.symm]
    change (r.baseDirection:Plane)⁻¹*(r.baseDirection:Plane)=1
    exact inv_mul_cancel₀ r.baseDirection.coe_ne_zero

theorem reference_eq (r : Reference) (turn : Circle) :
    SourceArcCenteredReference.reference (turn*r.baseDirection) (normalizedShift r) =
      fun s=>rotateConfiguration turn (r.config (r.Ta+s)) := by
  have hc (x:Plane):(r.baseDirection:Plane)*(rotation r.baseDirection).symm x=x:=by
    change (r.baseDirection:Plane)*((r.baseDirection:Plane)⁻¹*x)=x
    rw [←mul_assoc,mul_inv_cancel₀ r.baseDirection.coe_ne_zero,one_mul]
  funext s i
  fin_cases i <;> simp [SourceArcCenteredReference.reference,normalizedShift,rotateOrbit,
    rotateState,rotateConfiguration,Reference.config,centralState_zero,centralState_one,
    centralState_two,centralState_three,rotation_apply,hc]

end EulerLean.Patch.BootstrapOutgoingPairReference
