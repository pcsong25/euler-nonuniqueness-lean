import EulerLean.Patch.BootstrapJointContact
import EulerLean.Patch.BootstrapFiniteStepContinuation

/-! Consequences on one finite physical pair of the scale chosen for
joint continuation. At a measured donor the restart uses no shooting
phase for the next receiver. Only its subsequent positive growth uses
the phase of that receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapContinuationOnScale
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapClosedStopAlternatives BootstrapOriginalRegimeAtContact BootstrapJointContact
open BootstrapFiniteStepContinuation BootstrapContinuationEstimates BootstrapSingleStepAdmission

def Result {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (d:Costs) (h:Pair q L N hq) (Cfr Cevt tol:ℝ):Prop:=
  Regime C B r h 0 ∧ (∀H,Regime C B r h H → Estimates C B r d h H Cfr Cevt tol) ∧
  Continuation C B r h ∧
  (∃H,Boundary C B r h H ∧ (SignedContacts C B h H → Regime C B r h H ∧ (H=1 ∨ BootstrapQuietFaceAlternative.Face C h H))) ∧
  (∀n<N,∀te:ℝ,Regime C B r h te → outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te →
    Reopens C B r h te ∧ (Admitted h n te → StepResult C B r h n te)) ∧
  ((∀H∈Icc (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → SignedContacts C B h H) →
    (∀t∈Icc (0:ℝ) 1,QuietAt C h t) → Regime C B r h 1 ∧ BootstrapAllFiniteStepEvents.Events C B r h)

theorem eventually_apply {q cw Cw ent δloc hStar δstar ε₀ Kfloor:ℝ} (hcw:0<cw)
    (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent) (h3:3≤q) {C:Constants} {r:Reference} {d:Costs}
    (hr:r.valid C) (fixed:Fixed C r d δloc hStar δstar ε₀ Kfloor) (hu:2*hStar≤1/16) (hd:δstar≤1/16) (he:ε₀≤1/16)
    (hB:(comparisonConstants C d cw Cw ent).admissible):
    let B:=comparisonConstants C d cw Cw ent
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ Cfr Cevt tol:ℝ},
    Prepared h C.BRef (r.orbit r.Ta) ψ → (∀H,Regime C B r h H → Estimates C B r d h H Cfr Cevt tol) →
    (∀H∈Ioc (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → Physical C r h H) →
    (∀H∈Ioo (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → Regime C B r h H →
      ∀U∈Ioc H (1:ℝ),(∀t∈Icc H U,QuietAt C h t) → ∃V∈Ioc H U,Physical C r h V) →
    Result C B r d h Cfr Cevt tol:=by
  let B:=comparisonConstants C d cw Cw ent
  have hκ:(0:ℝ)<1/4:=by norm_num
  have hU:2*C.hStar≤1/16:=fixed.exitHeight ▸ hu
  have hδ:C.δstar≤1/16:=fixed.chart ▸ hd
  have hε:C.ε₀≤1:=fixed.accuracy ▸ he.trans (by norm_num)
  have large:1024≤C.Kout:=(le_max_left ..).trans ((le_max_right ..).trans fixed.outer)
  have hK:1≤C.Kout:=(by norm_num:(1:ℝ)≤1024).trans large
  have allowances (st:Stage):1≤C.patchAllowance st:=by
    cases st with
    | chart => exact fixed.rotation
    | arc => exact fixed.rotation.trans fixed.chartArc
    | pair => exact fixed.rotation.trans (fixed.chartArc.trans fixed.arcPair)
  filter_upwards [BootstrapInitialWholeRegime.eventually_weak hκ le_rfl h3 C B r hr hB fixed.inner hU hδ fixed.arcTube fixed.cone hK hε allowances fixed.action rfl rfl le_rfl,
    BootstrapJointContact.eventually_join hcw supply hκ le_rfl h3 C B r hr hB rfl rfl large fixed.inner hU hδ fixed.arcTube fixed.cone rfl rfl le_rfl le_rfl,
    BootstrapFiniteStepContinuation.eventually_steps h3 hr B hB hU hδ fixed.arcTube fixed.cone d fixed.flight.2.2,
    BootstrapFiniteStepContinuation.eventually_complete h3 hr B hB d,
    BootstrapSingleStepAdmission.eventually_at_entry h3 hr B hU hδ fixed.arcTube fixed.cone] with L initial join steps complete atEntry
  intro N hq h ψ Cfr Cevt tol prep estimates closed right
  obtain ⟨reg0,seed⟩:=initial prep
  have cont:=join prep (le_refl d.A) (le_refl d.A) reg0 (from_initial reg0 seed) (fun H reg=>by
    have e:=estimates H reg
    exact ⟨e.2.2.2.2.1,e.2.2.1,fun n hn te hit=>⟨(e.2.2.2.2.2 n hn te hit).1.le,(e.2.2.2.2.2 n hn te hit).2.2⟩⟩) closed right
  obtain ⟨H,bound⟩:=exists_boundary reg0
  refine ⟨reg0,estimates,cont,⟨H,bound,face_or_end bound cont⟩,?_,complete reg0 cont estimates⟩
  intro n hn te reg hit
  exact ⟨(cont te reg.2.2.choose_spec.2.1.1 (fun t ht=>BootstrapSectionRestriction.regime_prefix ht.1 ht.2.le reg)
    (atEntry reg hn hit)).2,steps cont estimates n hn te reg hit⟩

end EulerLean.Patch.BootstrapContinuationOnScale
