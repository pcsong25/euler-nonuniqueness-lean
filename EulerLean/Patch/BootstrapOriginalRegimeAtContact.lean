import EulerLean.Patch.BootstrapDelayedRegimeAtContact
import EulerLean.Patch.BootstrapDelayedSignedRecovery

/-! Restore a whole original regime at a finite first contact. The previously
proved delayed regime supplies the same physical histories to the scalar
comparison. The signed hypothesis refers to the measured adjacent direction,
actual line of centers and original real quiet phase at the donor event. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalRegimeAtContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapSectionTimes Definition41 BootstrapDelayedComparison BootstrapDelayedRegimeAtContact
open BootstrapScatteringDirection BootstrapComparisonRunningErrors SourceNormalizationJetsC1 ReceiverShootingPhaseInterval

/-- The signed shooting interval is used only for a currently active receiver
whose true entrance allowance has elapsed. Every real angle lifts the measured
donor exit of this same physical pair. -/
def SignedContacts {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:Constants)
    (h:Pair q L N hq) (H:ℝ):Prop:=∀n<N,∀te:ℝ,Active C h H n te H → B.sEnt≤(H-te)/tau q L n →
    ∀Φ:Phases n,PhaseData h n Φ te → ∃θ:ℝ,Circle.exp θ=turn h (n+1) te ∧
      ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Φ=z+(k:ℝ)*Real.pi

theorem eventually_restore {cw Cw ent κ q:ℝ} (hcw:0<cw) (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent)
    (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (B:Constants) (r:Reference)
    (hr:r.valid C) (hB:B.admissible) (hc:B.cw=cw) (he:B.sEnt=ent)
    (hOut:1024≤C.Kout) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) (hw:B.κ=κ) (hΛ:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},
    Histories C B h H → Regime C (delayed B) r h H → BootstrapDonorImpulse.InitiallyZero h →
    (∀n<N,BootstrapOriginalLowerData.Matching h n ∧ BootstrapOriginalAdjacentLine.InitialGap h n) → SignedContacts C B h H →
    Regime C B r h H:=by
  obtain ⟨Z,hZ,paid⟩:=BootstrapDelayedSignedRecovery.eventually_on_delayed hcw supply hκ hκmax h3 C r hr hOut hu hδ ha hk
  filter_upwards [paid B hB hc he hcs hw hΛ,BootstrapMeasuredOutgoingSection.at_outgoing h3 hr (delayed B) hu hδ ha hk hOut hZ]
    with L recover geometry
  intro N hq h H histories delayedReg hz initials sign
  let Q:=delayedReg.2.2.choose
  have matched:=delayedReg.2.2.choose_spec.1
  have geom:=delayedReg.2.2.choose_spec.2.1
  refine ⟨h3,hr,Q,matched,geom,hB,?_⟩
  intro n hn
  obtain ⟨Φ,G,hist⟩:=histories n hn
  refine ⟨Φ,G,?_⟩
  intro te t ht active
  rcases ht.2.lt_or_eq with lt|eq
  · exact (hist te t ht active).2 lt
  · subst t
    have hte:=(BootstrapOutgoingPairGeometry.entry_mem delayedReg hn active.2.1)
    let τ:=tau q L n
    let S:=(H-te)/τ
    have hτ:0<τ:=tau_pos ..
    have hS:0≤S:=div_nonneg (sub_nonneg.mpr hte.2) hτ.le
    have inv:time te τ S=H:=by unfold time S;rw [mul_div_cancel₀ _ hτ.ne'];ring
    have atH:=(hist te H ht active).1
    by_cases late:B.sEnt≤S
    · obtain ⟨θ,hθ,z,hi,k,hp⟩:=sign n hn te active late Φ (BootstrapComparisonOpenness.phase_mono atH.1 hte.2)
      have ch:Proposition51.Chart C h n H te S:=⟨hS,inv.le,inv ▸ active.2.2.2⟩
      have tr:Proposition51.Tracks C (delayed B) h n Φ G te S:=by
        intro u hu
        have start:te≤time te τ u:=le_add_of_nonneg_right (mul_nonneg hτ.le hu.1)
        have ending:time te τ u≤H:=(add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.2 hτ.le)).trans_eq inv
        exact (hist te _ ⟨hte.1.trans start,ending⟩ ⟨hn,active.2.1,start,
          BootstrapCoarserCharts.charts_on_prefix active.2.2.2 le_rfl ending 1⟩).1
      have zeta:‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z:=
        (geometry delayedReg hn active.2.1 Q matched).2.2.2.2.1.le
      have all:=recover delayedReg hz (initials n hn).1 hn (initials n hn).2 active.2.1 ch tr zeta hθ
        (fun _=>⟨z,hi,k,hp⟩)
      exact inv ▸ all.2 S ⟨hS,le_rfl⟩
    · exact original_at atH (fun hlate=>False.elim (late hlate))

theorem eventually_close {cw Cw ent κ q:ℝ} (hcw:0<cw) (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent)
    (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (B:Constants) (r:Reference)
    (hr:r.valid C) (hB:B.admissible) (hc:B.cw=cw) (he:B.sEnt=ent)
    (hOut:1024≤C.Kout) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) (hw:B.κ=κ) (hΛ:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ)
    (hCgraph:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg) (hclock:BootstrapStrictEventClock.coefficient B.Csched C.Tplus≤B.Cclock):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ} {Q:ℕ→Circle},H∈Ioc (0:ℝ) 1 →
    (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Proposition45Parameters.conclusion (H:=t) C h) →
    Matched C r h H Q → BootstrapRegimeGeometry.Geometry C h H r.orbit (fun n=>Q n*r.baseDirection) →
    BootstrapDonorImpulse.InitiallyZero h → (∀n<N,BootstrapOriginalLowerData.Matching h n ∧ BootstrapOriginalAdjacentLine.InitialGap h n) →
    SignedContacts C B h H → Regime C B r h H:=by
  filter_upwards [BootstrapDelayedRegimeAtContact.eventually_histories hκ hκmax h3 C B r hr hB hcs hu hδ ha hk hw hΛ hCgraph hclock,
    eventually_restore hcw supply hκ hκmax h3 C B r hr hB hc he hOut hcs hu hδ ha hk hw hΛ] with L hist restore
  intro N hq h H Q hH old matched geom hz ini signed
  have h:=hist hH old hz (fun n hn=>(ini n hn).1)
  exact restore h (regime h3 hr hB matched geom h) hz ini signed

end EulerLean.Patch.BootstrapOriginalRegimeAtContact
