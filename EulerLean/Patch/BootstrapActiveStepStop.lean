import EulerLean.Patch.BootstrapClosedStopAlternatives
import EulerLean.Patch.BootstrapMeasuredStepDeadlines

/-! The alternative on one measured finite step. An earlier positive section
restarts the arc. An earlier outgoing section completes this step immediately.
The quiet history is used only up to the clock for this receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapActiveStepStop
open Set Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapSectionTimes BootstrapClosedStopAlternatives BootstrapOriginalRegimeAtContact
open BootstrapSectionRestriction BootstrapMeasuredStepDeadlines
variable {q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
  {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

/-- The original quiet face at which this receiver stops has no right
interval inside its closed box, even if some quiet coordinates had touched
their boundary on an earlier interval. -/
def QuietStop (C:Constants) (B:BootstrapRegimeComparison.Constants) (r:Reference)
    (h:Pair q L N hq) (n:ℕ) (te deadline:ℝ):Prop:=
  ∃H∈Ico te deadline,Regime C B r h H ∧ BootstrapQuietFaceAlternative.Face C h H ∧
    (∀tout:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some tout → H≤tout) ∧
    ∀U∈Ioc H deadline,¬(∀t∈Icc H U,QuietAt C h t)

theorem alternative {te D:ℝ} (regAtDonor:Regime C B r h te) (hD:D∈Icc te (1:ℝ))
    (continueAt:Continuation C B r h)
    (admission:∀H,Boundary C B r h H → H∈Icc te D →
      (∀tout:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some tout → H≤tout) →
      SignedContacts C B h H)
    (measured:∀H,te≤H → Regime C B r h H → ∀tout:ℝ,
      outgoing q L N n H C.hStar C.Rout (tags h)=some tout → Reached (n:=n) C B r h te)
    (atDeadline:Regime C B r h D → ∃tout:ℝ,outgoing q L N n D C.hStar C.Rout (tags h)=some tout):
    Reached (n:=n) C B r h te ∨ QuietStop C B r h n te D:=by
  classical
  by_cases reached:Reached (n:=n) C B r h te
  · exact Or.inl reached
  have time:=regAtDonor.2.2.choose_spec.2.1.1
  obtain ⟨H,bdy⟩:=exists_boundary (regime_prefix le_rfl time.1 regAtDonor)
  have prior:=previous_le bdy regAtDonor
  have absent (regD:Regime C B r h D):False:=by
    obtain ⟨tout,hit⟩:=atDeadline regD
    exact reached (measured D hD.1 regD tout hit)
  have hHD:H≤D:=by
    by_contra bad
    exact absent (bdy.2.1 D ⟨time.1.trans hD.1,lt_of_not_ge bad⟩)
  have noEarlier (tout:ℝ) (hit:outgoing q L N n H C.hStar C.Rout (tags h)=some tout):H≤tout:=by
    by_contra bad
    have lt:=lt_of_not_ge bad
    rcases le_total tout te with early|later
    · have out:outgoing q L N n te C.hStar C.Rout (tags h)=some tout:=
        (outgoing_prefix h regAtDonor.1 time.1 bdy.1 prior).trans (clip_some.mpr ⟨hit,early⟩)
      exact reached (measured te le_rfl regAtDonor tout out)
    · have nonneg:=time.1.trans later
      have out:outgoing q L N n tout C.hStar C.Rout (tags h)=some tout:=
        (outgoing_prefix h regAtDonor.1 nonneg bdy.1 lt.le).trans (clip_some.mpr ⟨hit,le_rfl⟩)
      exact reached (measured tout later (bdy.2.1 tout ⟨nonneg,lt⟩) tout out)
  have signed:=admission H bdy ⟨prior,hHD⟩ noEarlier
  obtain ⟨reg,reopen⟩:=continueAt H bdy.1 bdy.2.1 signed
  have before:H<D:=lt_of_le_of_ne hHD (fun eq=>absent (eq ▸ reg))
  have face:=((face_or_end bdy continueAt signed).2).resolve_left (ne_of_lt (before.trans_le hD.2))
  refine Or.inr ⟨H,⟨prior,before⟩,reg,face,noEarlier,?_⟩
  intro U hu quiet
  obtain ⟨V,hV,regV⟩:=reopen U ⟨hu.1,hu.2.trans hD.2⟩ quiet
  exact bdy.2.2 V ⟨hV.1,hV.2.trans (hu.2.trans hD.2)⟩ regV

theorem reached_of_quiet {te D:ℝ} (result:Reached (n:=n) C B r h te ∨ QuietStop C B r h n te D)
    (quiet:∀t∈Icc te D,QuietAt C h t):Reached (n:=n) C B r h te:=by
  rcases result with yes|⟨H,time,_,_,_,leaves⟩
  · exact yes
  · exact (leaves D ⟨time.2,le_rfl⟩ (fun t ht=>quiet t ⟨time.1.trans ht.1,ht.2⟩)).elim

end EulerLean.Patch.BootstrapActiveStepStop
