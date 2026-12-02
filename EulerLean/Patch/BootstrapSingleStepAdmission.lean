import EulerLean.Patch.BootstrapSingleStepSectionOrder
import EulerLean.Patch.BootstrapSourceBoxPhase

/-! A measured shooting phase at one attained donor controls all active
comparisons until its receiver's first outgoing section. No phase from any
other receiver is part of the admission hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSingleStepAdmission
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapSectionTimes Definition41 BootstrapScatteringDirection ReceiverShootingPhaseInterval
open BootstrapOriginalRegimeAtContact BootstrapSectionRestriction
open HierarchySourceCurrentWeightedDefectC1

def Admitted {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (te:ℝ):Prop:=
  ∃(Φ:Phases n) (θ:ℝ),PhaseData h n Φ te ∧ Circle.exp θ=turn h (n+1) te ∧
    ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Φ=z+(k:ℝ)*Real.pi

variable {q L te H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:BootstrapRegimeGeometry.Constants} {B:Constants} {r:Reference}

theorem phase_at_donor (old:Regime C B r h te) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hn:n<N)
    (given:Admitted h n te) {Ψ:Phases n} (hΨ:PhaseData h n Ψ te):
    ∃θ:ℝ,Circle.exp θ=turn h (n+1) te ∧
      ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Ψ=z+(k:ℝ)*Real.pi:=by
  obtain ⟨Φ,θ,hΦ,turnEq,z,hz,k,phase⟩:=given
  have geom:=old.2.2.choose_spec.2.1
  have boxes (t:ℝ) (ht:t∈Icc 0 te):axes q L n (tags h 0) t∈SourceQuietChartClosure.sourceBox:=
    BootstrapChartMaterial.source_box_of_chart hu hδ ((geom.2.2 0 n hn.le t ht).2.2.2.2.1 (Or.inl rfl)).1
  have p:=hΦ (Fin.last n) 0
  have s:=hΨ (Fin.last n) 0
  have same:=BootstrapSourceBoxPhase.unique geom.1.1 boxes p.1 s.1 (p.2.1.trans s.2.1.symm) p.2.2 s.2.2
  refine ⟨θ,turnEq,z,hz,k,?_⟩
  unfold BootstrapSignedSectionTime.phase at phase ⊢
  rwa [←same ⟨geom.1.1,le_rfl⟩]

theorem on_chosen_phase (old:Regime C B r h te) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hn:n<N)
    {Ψ:Phases n} (p:PhaseData h n Ψ te):Admitted h n te ↔ ∃θ:ℝ,Circle.exp θ=turn h (n+1) te ∧
      ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Ψ=z+(k:ℝ)*Real.pi:=
  ⟨fun v=>phase_at_donor old hu hδ hn v p,fun ⟨θ,hθ,hp⟩=>⟨Ψ,θ,p,hθ,hp⟩⟩

theorem on_prefix (old:Regime C B r h te) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hn:n<N)
    (unit:H∈Icc te 1) (hit:outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te)
    (before:∀u:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some u → H≤u)
    (seam:H=te → ∀k<N,positive q L N k H C.hStar C.Rout (tags h)=some H →
      outgoing q L N k H C.hStar C.Rout (tags h)≠some H)
    (admitPhase:B.sEnt≤(H-te)/tau q L n → Admitted h n te):SignedContacts C B h H:=by
  have nz:=old.2.2.choose_spec.2.1.1.1
  have donor:=hit
  rw [outgoing_prefix h old.1 nz ⟨nz.trans unit.1,unit.2⟩ unit.1] at donor
  have actual:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te:=(clip_some.mp donor).1
  intro k hk u active late Ψ path
  obtain ⟨rfl,rfl⟩:=BootstrapSingleStepSectionOrder.only_late_receiver old.2.2.choose_spec.2.2.1 hn unit.1 actual before seam active late
  exact phase_at_donor old hu hδ hn (admitPhase late) path

theorem after_donor (old:Regime C B r h te) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hn:n<N)
    (unit:H∈Ioc te 1) (hit:outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te)
    (before:∀u:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some u → H≤u)
    (admitPhase:B.sEnt≤(H-te)/tau q L n → Admitted h n te):SignedContacts C B h H:=
  on_prefix old hu hδ hn ⟨unit.1.le,unit.2⟩ hit before (fun eq=>False.elim (unit.1.ne' eq)) admitPhase

theorem eventually_on_step {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (B:Constants) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {te H:ℝ},Regime C B r h te → n<N →
    H∈Icc te 1 → outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te →
    (∀u:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some u → H≤u) →
    (B.sEnt≤(H-te)/tau q L n → Admitted h n te) → SignedContacts C B h H:=by
  have hTa:=hr.2.2.1
  filter_upwards [BootstrapOutgoingEntryLocalization.eventually_ordinary h3 hr B hu hδ ha hk (half_pos hTa)] with L flight
  intro N n hq h te H old hn unit hit before given
  apply on_prefix old hu hδ hn unit hit before _ given
  intro equal
  subst H
  intro k hk pos out
  obtain ⟨ts,_,hp,near,_⟩:=flight old hk out _ old.2.2.choose_spec.1
  have eq:ts=te:=Option.some.inj (hp.symm.trans pos)
  subst ts
  rw [sub_self,zero_div,zero_sub,abs_neg,abs_of_pos hTa] at near
  exact (not_lt_of_ge (half_le_self hTa.le)) near

/-- At the donor horizon itself, the full original sign predicate is vacuous.
The positive entrance time excludes the new receiver, and the actual measured
arc flight has already removed all deeper receivers from their charts. -/
theorem eventually_at_entry {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (B:Constants) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {te:ℝ},Regime C B r h te → n<N →
    outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te → SignedContacts C B h te:=by
  filter_upwards [eventually_on_step h3 hr B hu hδ ha hk] with L step
  intro N n hq h te old hn hit
  apply step old hn ⟨le_rfl,old.2.2.choose_spec.2.1.1.2⟩ hit
  · intro u out
    obtain ⟨ts,hts,_,v,hv,donor⟩:=BootstrapSingleStepSectionOrder.predecessor hn out
    exact (Option.some.inj (hit.symm.trans donor)).le.trans (hv.trans hts)
  · intro elapsed
    rw [sub_self,zero_div] at elapsed
    exact False.elim ((not_le_of_gt old.2.2.choose_spec.2.2.1.2.2.2.2.2.2.2.2.1) elapsed)

end EulerLean.Patch.BootstrapSingleStepAdmission

