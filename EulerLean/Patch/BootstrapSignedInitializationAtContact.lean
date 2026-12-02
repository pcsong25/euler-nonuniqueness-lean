import EulerLean.Patch.BootstrapOriginalRegimeAtContact

/-! At a limit from the left, an already active signed lower bound passes
to the contact on its original material path. The source phase interval is
needed only at a receiver's exact first initialization time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSignedInitializationAtContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 BootstrapSectionTimes Definition41
open BootstrapDelayedComparison BootstrapDelayedRegimeAtContact BootstrapScatteringDirection
open ReceiverShootingPhaseInterval CurrentWeightedDifferenceIntegral

def AtThreshold {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:Constants)
    (h:Pair q L N hq) (H:ℝ):Prop:=∀n<N,∀te:ℝ,Active C h H n te H → (H-te)/tau q L n=B.sEnt →
    ∀Φ:Phases n,PhaseData h n Φ te → ∃θ:ℝ,Circle.exp θ=turn h (n+1) te ∧
      ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Φ=z+(k:ℝ)*Real.pi

theorem inherited_lower {q L te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:Constants} {Φ:Phases n} {G:Graphs n}
    (hB:B.admissible) (late:B.sEnt<S) (atEnd:At C (delayed B) h n Φ G te (time te (tau q L n) S))
    (past:∀u∈Ico B.sEnt S,At C B h n Φ G te (time te (tau q L n) u)):
    B.cw/2*epsilon q L n≤weight (rate h te n Φ) S*(diff h te Φ S).1.2.1:=by
  have ent:0≤B.sEnt:=hB.2.2.2.2.2.2.2.2.1.le
  have inv (u:ℝ):(time te (tau q L n) u-te)/tau q L n=u:=by
    unfold time
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos ..).ne']
  have ha:=atEnd.2.2.1
  have hd:=atEnd.2.2.2.1
  rw [inv S] at ha hd
  have regular:=((BootstrapRunningWeightedNorm.weight_continuous (ent.trans late.le) ha).mul hd.fst.snd.fst).mono
    (Icc_subset_Icc ent le_rfl)
  have lower (u:ℝ) (hu:u∈Ico B.sEnt S):B.cw/2*epsilon q L n≤weight (rate h te n Φ) u*(diff h te Φ u).1.2.1:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,lo,_,_⟩:=past u hu
    rw [inv u] at lo
    exact lo hu.1
  have cl:=closure_Ico late.ne
  exact le_on_closure lower continuousOn_const (cl ▸ regular) (cl ▸ right_mem_Icc.mpr late.le)

theorem eventually_close {cw Cw ent κ q:ℝ} (hcw:0<cw) (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent)
    (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (B:Constants) (r:Reference)
    (hr:r.valid C) (hB:B.admissible) (hc:B.cw=cw) (he:B.sEnt=ent)
    (hOut:1024≤C.Kout) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) (hw:B.κ=κ) (hΛ:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ)
    (hCg:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg) (hclock:BootstrapStrictEventClock.coefficient B.Csched C.Tplus≤B.Cclock):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ} {Q:ℕ→Circle},H∈Ioc (0:ℝ) 1 →
    (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Proposition45Parameters.conclusion (H:=t) C h) →
    Matched C r h H Q → BootstrapRegimeGeometry.Geometry C h H r.orbit (fun n=>Q n*r.baseDirection) →
    BootstrapDonorImpulse.InitiallyZero h → (∀n<N,BootstrapOriginalLowerData.Matching h n ∧ BootstrapOriginalAdjacentLine.InitialGap h n) →
    AtThreshold C B h H → Regime C B r h H:=by
  obtain ⟨Z,hZ,paid⟩:=BootstrapDelayedSignedRecovery.eventually_on_delayed hcw supply hκ hκmax h3 C r hr hOut hu hδ ha hk
  filter_upwards [BootstrapDelayedRegimeAtContact.eventually_histories hκ hκmax h3 C B r hr hB hcs hu hδ ha hk hw hΛ hCg hclock,
    paid B hB hc he hcs hw hΛ,BootstrapMeasuredOutgoingSection.at_outgoing h3 hr (delayed B) hu hδ ha hk hOut hZ]
    with L histories recover geometry
  intro N hq h H Q hH old matched geom hz ini init
  have trace:=histories hH old hz (fun n hn=>(ini n hn).1)
  have delayedReg:=regime h3 hr hB matched geom trace
  refine ⟨h3,hr,Q,matched,geom,hB,?_⟩
  intro n hn
  obtain ⟨Φ,G,hist⟩:=trace n hn
  refine ⟨Φ,G,?_⟩
  intro te t ht active
  rcases ht.2.lt_or_eq with earlier|eq
  · exact (hist te t ht active).2 earlier
  subst t
  let τ:=tau q L n
  let S:=(H-te)/τ
  have hτ:0<τ:=tau_pos ..
  have hte:=BootstrapOutgoingPairGeometry.entry_mem delayedReg hn active.2.1
  have hS:0≤S:=div_nonneg (sub_nonneg.mpr hte.2) hτ.le
  have inv:time te τ S=H:=by unfold time S;rw [mul_div_cancel₀ _ hτ.ne'];ring
  have atH:=(hist te H ht active).1
  have sub (u:ℝ) (hu:u∈Icc 0 S):=by
    have start:te≤time te τ u:=le_add_of_nonneg_right (mul_nonneg hτ.le hu.1)
    have ending:time te τ u≤H:=(add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.2 hτ.le)).trans_eq inv
    exact hist te _ ⟨hte.1.trans start,ending⟩ ⟨hn,active.2.1,start,
      BootstrapCoarserCharts.charts_on_prefix active.2.2.2 le_rfl ending 1⟩
  apply original_at atH
  intro late
  rcases lt_or_eq_of_le late with after|first
  · apply inherited_lower hB after (inv ▸ atH)
    intro u hu
    have tlt:time te τ u<H:=by
      rw [←inv]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hu.2 hτ) te
    exact (sub u ⟨hB.2.2.2.2.2.2.2.2.1.le.trans hu.1,hu.2.le⟩).2 tlt
  · obtain ⟨θ,hθ,z,hi,k,hp⟩:=init n hn te active first.symm Φ (BootstrapComparisonOpenness.phase_mono atH.1 hte.2)
    have near:‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z:=
      (geometry delayedReg hn active.2.1 Q matched).2.2.2.2.1.le
    have ch:Proposition51.Chart C h n H te S:=⟨hS,inv.le,inv ▸ active.2.2.2⟩
    have all:=recover delayedReg hz (ini n hn).1 hn (ini n hn).2 active.2.1 ch
      (fun u hu=>(sub u hu).1) near hθ (fun _=>⟨z,hi,k,hp⟩)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,lower,_,_⟩:=inv ▸ all.2 S ⟨hS,le_rfl⟩
    exact lower late

end EulerLean.Patch.BootstrapSignedInitializationAtContact

