import EulerLean.Patch.BootstrapActiveStepStop
import EulerLean.Patch.BootstrapContinuationEstimates
import EulerLean.Patch.BootstrapMeasuredPhysicalDeadline
import EulerLean.Patch.BootstrapSingleStepAdmission

/-! The source step uses its one measured shooting phase. Its quiet
condition ends at the combined physical deadline. At either new section
the same original pair can restart on a weak quiet neighborhood. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFiniteStepContinuation
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapClosedStopAlternatives BootstrapMeasuredPhysicalDeadline BootstrapMeasuredStepDeadlines
open BootstrapContinuationEstimates BootstrapSectionRestriction BootstrapActiveStepStop BootstrapSingleStepAdmission
open BootstrapOriginalRegimeAtContact

def StepResult {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (h:Pair q L N hq) (n:ℕ) (te:ℝ):Prop:=
  let D:=deadline q L C B n te
  D∈Ioo te 1 ∧ (Reached (n:=n) C B r h te ∨ QuietStop C B r h n te D) ∧
  ((∀t∈Icc te D,QuietAt C h t) → Reached (n:=n) C B r h te) ∧
  ∀H∈Icc te D,Regime C B r h H →
    (∀tout:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some tout → H≤tout) → Reopens C B r h H

theorem eventually_steps {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (d:Costs) (flight:r.Ta+d.window<C.Tplus):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {Cfr Cevt tol:ℝ},Continuation C B r h →
    (∀H,Regime C B r h H → Estimates C B r d h H Cfr Cevt tol) →
    ∀n<N,∀te:ℝ,Regime C B r h te → outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te →
      Admitted h n te → StepResult C B r h n te:=by
  filter_upwards [BootstrapSingleStepAdmission.eventually_on_step h3 hr B hu hd ha hk,
    BootstrapMeasuredPhysicalDeadline.eventually_on_donor h3 C r hr B hB] with L sign deadlineAt
  intro N hq h Cfr Cevt tol continuation estimates n hn te reg hit adm
  let D:=deadline q L C B n te
  obtain ⟨hD,donorD,finish⟩:=deadlineAt reg hn hit
  have admitAt (H:ℝ) (time:H∈Icc te D) (before:∀tout:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some tout → H≤tout):
      SignedContacts C B h H:=sign reg hn ⟨time.1,time.2.trans hD.2.le⟩ hit before (fun _=>adm)
  have measured (H:ℝ) (hte:te≤H) (current:Regime C B r h H) (tout:ℝ)
      (out:outgoing q L N n H C.hStar C.Rout (tags h)=some tout):Reached (n:=n) C B r h te:=by
    have converted:=outgoing_prefix (n:=n+1) (hStar:=C.hStar) (Rout:=C.Rout) h h3 reg.2.2.choose_spec.2.1.1.1 current.2.2.choose_spec.2.1.1 hte
    have donor:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te:=(clip_some.mp (converted.symm.trans hit)).1
    have rows:=estimates H current
    exact of_outgoing current flight rows.1 rows.2.2.1 hn donor ((rows.2.2.2.2.2 n hn te donor).2.2) out
  have outcome:=alternative (D:=D) reg ⟨hD.1.le,hD.2.le⟩ continuation (fun H _ time=>admitAt H time) measured
    (fun current=>by
      obtain ⟨tout,_,out⟩:=(finish current (fun donor=>((estimates D current).2.2.2.2.2 n hn te donor).2.2)).1
      exact ⟨tout,out⟩)
  refine ⟨hD,outcome,reached_of_quiet outcome,?_⟩
  intro H time current before
  exact (continuation H current.2.2.choose_spec.2.1.1 (fun t ht=>regime_prefix ht.1 ht.2.le current) (admitAt H time before)).2

/-- Through the final endpoint the native ordered options occur for all
ordinary receivers, including the one at index zero. -/
theorem eventually_complete {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (d:Costs):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {Cfr Cevt tol:ℝ},
    Regime C B r h 0 → Continuation C B r h → (∀H,Regime C B r h H → Estimates C B r d h H Cfr Cevt tol) →
    (∀H∈Icc (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → SignedContacts C B h H) →
    (∀t∈Icc (0:ℝ) 1,QuietAt C h t) → Regime C B r h 1 ∧ BootstrapAllFiniteStepEvents.Events C B r h:=by
  filter_upwards [BootstrapAllFiniteStepEvents.eventually_at_one h3 hr B hB] with L all
  intro N hq h Cfr Cevt tol initial continuation estimates signed quiet
  have reg:=through_one initial continuation signed quiet
  exact ⟨reg,all reg (fun n hn te hit=>((estimates 1 reg).2.2.2.2.2 n hn te hit).2.2)⟩

end EulerLean.Patch.BootstrapFiniteStepContinuation
