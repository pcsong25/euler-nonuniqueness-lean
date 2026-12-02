import EulerLean.Patch.BootstrapFirstDonorContact

/-! Comparison at every level of the same finite cutoff. Finished receivers
retain their histories through the actual positive event. A receiver first
entered at H uses the original pre-entry estimate before H. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDelayedRegimeAtContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapSectionTimes BootstrapSectionRestriction Definition41 BootstrapDelayedComparison
open BootstrapJointMaterialAtSupremum

def Histories {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:Constants) (h:Pair q L N hq) (H:ℝ):Prop:=
  ∀n<N,∃(Φ:Phases n)(G:Graphs n),∀te t,t∈Icc (0:ℝ) H → Active C h H n te t →
    At C (delayed B) h n Φ G te t ∧ (t<H → At C B h n Φ G te t)

variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {B:Constants} {C:BootstrapRegimeGeometry.Constants} {r:Reference}

theorem comparison (hB:B.admissible) (hist:Histories C B h H):Comparison C (delayed B) h H:=by
  refine ⟨admissible hB,?_⟩
  intro n hn
  obtain ⟨Φ,G,hist⟩:=hist n hn
  exact ⟨Φ,G,fun te t ht ha=>(hist te t ht ha).1⟩

theorem regime (h3:3≤q) (hr:r.valid C) (hB:B.admissible) {turn:ℕ→Circle} (matchRef:Matched C r h H turn)
    (geo:BootstrapRegimeGeometry.Geometry C h H r.orbit (fun n=>turn n*r.baseDirection))
    (hist:Histories C B h H):Regime C (delayed B) r h H:=⟨h3,hr,turn,matchRef,geo,comparison hB hist⟩

private theorem completed (h3:3≤q) (hH:H∈Ioc (0:ℝ) 1) (old:∀t∈Ico (0:ℝ) H,Regime C B r h t) (hn:n<N)
    {ts:ℝ} (hp:positive q L N n H C.hStar C.Rout (tags h)=some ts) (hts:ts∈Ico (0:ℝ) H):
    ∃(Φ:Phases n)(G:Graphs n),∀te t,t∈Icc (0:ℝ) H → Active C h H n te t →At C B h n Φ G te t:=by
  have hs:=old ts hts
  obtain ⟨Φ,G,older⟩:=hs.2.2.choose_spec.2.2.2 n hn
  refine ⟨Φ,G,?_⟩
  intro te t ht act
  have le:=((act.2.2.2.resolve_left (by decide)).2 ts hp)
  have hit:outgoing q L N (n+1) ts C.hStar C.Rout (tags h)=some te:=by
    rw [outgoing_prefix h h3 hts.1 ⟨hH.1.le,hH.2⟩ hts.2.le]
    exact clip_some.mpr ⟨act.2.1,act.2.2.1.trans le⟩
  exact older te t ⟨ht.1,le⟩ ⟨hn,hit,act.2.2.1,(inStage_prefix h h3 hts.1 ⟨hH.1.le,hH.2⟩ hts.2.le 1 .chart le).mpr act.2.2.2⟩

theorem eventually_histories {κ q:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (B:Constants) (r:Reference) (hr:r.valid C) (hB:B.admissible)
    (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hw:B.κ=κ) (hΛ:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ) (hCgraph:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg)
    (hclock:BootstrapStrictEventClock.coefficient B.Csched C.Tplus≤B.Cclock):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},H∈Ioc (0:ℝ) 1 →
    (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Proposition45Parameters.conclusion (H:=t) C h) →
    BootstrapDonorImpulse.InitiallyZero h → (∀n<N,BootstrapOriginalLowerData.Matching h n) → Histories C B h H:=by
  filter_upwards [BootstrapJointMaterialAtSupremum.eventually_paths hκ hκmax h3 C B hr.1 hB hcs hu hδ ha hk hw hΛ hCgraph,
    BootstrapFirstDonorContact.eventually_at_contact hκ hκmax h3 C r hr hu hδ ha hk B hB hcs hw hΛ hclock] with L material donor
  intro N hq h H hH prior hz hm n hn
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have old (t:ℝ) (ht:t∈Ico (0:ℝ) H):=(prior t ht).1
  by_cases done:∃ts<H,positive q L N n H C.hStar C.Rout (tags h)=some ts
  · obtain ⟨ts,lt,hp⟩:=done
    have hs:=(section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) hH.1.le (tags h) (N-n)).1 ts (by simpa [positive,hn.le] using hp)
    obtain ⟨Φ,G,past⟩:=completed h3 hH old hn hp ⟨hs.1,lt⟩
    exact ⟨Φ,G,fun te t ht act=>⟨at_of_original (past te t ht act),fun _=>past te t ht act⟩⟩
  · have hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H:=
      Or.inr ⟨hn,fun ts hp=>le_of_not_gt (fun lt=>done ⟨ts,lt,hp⟩)⟩
    obtain ⟨Φ,G,p⟩:=(material hH hc prior).1
    refine ⟨Φ,G,?_⟩
    intro te t ht act
    have hte:=(section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) hH.1.le (tags h) (N-(n+1))).2 te
      (by simpa [outgoing,hn] using act.2.1)
    rcases ht.2.lt_or_eq with lt|eq
    · have atPast:=BootstrapComparisonAtSupremum.earlier_at h3 hH le_rfl p old hte.1 ⟨ht.1,lt⟩ act
      exact ⟨at_of_original atPast,fun _=>atPast⟩
    · subst t
      refine ⟨?_,fun lt=>False.elim (lt_irrefl _ lt)⟩
      rcases hte.2.lt_or_eq with lt|eq
      · exact BootstrapComparisonAtSupremum.delayed_at h3 hH le_rfl hu hδ p old ⟨hte.1,lt⟩ act
      · subst te
        exact at_of_original (donor hH le_rfl p old hz (hm n hn) hn act.2.1).2.2

end EulerLean.Patch.BootstrapDelayedRegimeAtContact
