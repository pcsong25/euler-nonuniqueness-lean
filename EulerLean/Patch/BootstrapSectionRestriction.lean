import EulerLean.Patch.BootstrapFiniteSections
import EulerLean.Patch.Definition41

/-! Native sections on an earlier physical prefix retain every already
reached hit and discard precisely the genuinely later hits. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionRestriction
open Set Euler Vortex BootstrapFinitePair BootstrapSectionTimes

def clip (T:ℝ) (o:Option ℝ):Option ℝ:=by
  classical
  exact o.bind (fun t=>if t≤T then some t else none)

theorem first_prefix {F:ℝ→ℝ} {a T H level:ℝ} (hTH:T≤H)
    (hc:ContinuousOn F (Icc a H)):
    first F a T level=clip T (first F a H level):=by
  classical
  cases he:first F a H level with
  | none =>
    have hn:∀t∈Icc a H,F t≠level:=first_eq_none.mp he
    have hs:first F a T level=none:=first_eq_none.mpr
      (fun t ht=>hn t ⟨ht.1,ht.2.trans hTH⟩)
    simpa only [clip,he,Option.bind_none] using hs
  | some t =>
    have ht:=(first_spec hc).mp he
    by_cases h:t≤T
    · have hs:first F a T level=some t:=(first_spec (hc.mono (Icc_subset_Icc le_rfl hTH))).mpr
        ⟨⟨ht.1.1,h⟩,ht.2.1,ht.2.2⟩
      simpa only [clip,he,Option.bind_some,if_pos h] using hs
    · have hs:first F a T level=none:=first_eq_none.mpr
        (fun u hu=>ht.2.2 u ⟨hu.1,hu.2.trans_lt (lt_of_not_ge h)⟩)
      simpa only [clip,he,Option.bind_some,if_neg h] using hs

private theorem bind_first_prefix {F:ℝ→ℝ} {T H level:ℝ} (hTH:T≤H)
    (hc:ContinuousOn F (Icc (0:ℝ) H)) (o:Option ℝ) (ho:∀a,o=some a→0≤a):
    (clip T o).bind (fun a=>first F a T level)=clip T (o.bind (fun a=>first F a H level)):=by
  classical
  cases he:o with
  | none =>simp only [clip,Option.bind_none]
  | some a =>
    by_cases ha:a≤T
    · simpa only [clip,Option.bind_some,if_pos ha] using
        first_prefix hTH (hc.mono (Icc_subset_Icc (ho a he) le_rfl))
    · cases hf:first F a H level with
      | none =>simp only [clip,Option.bind_some,if_neg ha,Option.bind_none,hf]
      | some s =>
        have hs:¬s≤T:=by
          have hh:=(first_mem hf).1
          exact fun hst=>ha (hh.trans hst)
        simp only [clip,Option.bind_some,if_neg ha,Option.bind_none,hf,if_neg hs]

/-- Every recursively measured native section on [0,T] is the SAME
section measured on [0,H], if already reached by T. The actual physical
observables supply continuity, not a first-time consistency premise. -/
theorem sections_prefix {q L T H hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:0≤T) (hH:H∈Icc (0:ℝ) 1) (hTH:T≤H) (k:ℕ):
    (sections q L N T hStar Rout (tags h) k).1=clip T ((sections q L N H hStar Rout (tags h) k).1) ∧
    (sections q L N T hStar Rout (tags h) k).2=clip T ((sections q L N H hStar Rout (tags h) k).2):=by
  classical
  induction k with
  | zero =>simp only [sections,clip,Option.bind_none,Option.bind_some,if_pos hT,and_self]
  | succ k ih =>
    let n:=N-(k+1)
    have hc:ContinuousOn (MaterialCombinedGeometricStop.physicalDifference q L n (tags h)) (Icc (0:ℝ) H):=
      ((BootstrapFiniteSections.monitors_continuous h h3 n).1).mono (Icc_subset_Icc le_rfl hH.2)
    have hr:ContinuousOn (shapeRadius q L n (tags h)) (Icc (0:ℝ) H):=
      ((BootstrapFiniteSections.monitors_continuous h h3 n).2).mono (Icc_subset_Icc le_rfl hH.2)
    have hp:(sections q L N T hStar Rout (tags h) (k+1)).1=
        clip T ((sections q L N H hStar Rout (tags h) (k+1)).1):=by
      change ((sections q L N T hStar Rout (tags h) k).2.bind
        (fun a=>first (MaterialCombinedGeometricStop.physicalDifference q L n (tags h)) a T hStar))=_
      rw [ih.2]
      exact bind_first_prefix hTH hc _ (fun a ha=>(section_mem hH.1 (tags h) k).2 a ha |>.1)
    refine ⟨hp,?_⟩
    change ((sections q L N T hStar Rout (tags h) (k+1)).1.bind
      (fun a=>first (shapeRadius q L n (tags h)) a T Rout))=_
    rw [hp]
    exact bind_first_prefix hTH hr _ (fun a ha=>(section_mem hH.1 (tags h) (k+1)).1 a ha |>.1)

theorem clip_some {T s:ℝ} {o:Option ℝ}:
    clip T o=some s ↔ o=some s ∧ s≤T:=by
  classical
  cases o with
  | none =>simp [clip]
  | some a =>
    by_cases ha:a≤T
    · simp only [clip,Option.bind_some,if_pos ha,Option.some.injEq]
      exact ⟨fun h=>⟨h,h ▸ ha⟩,And.left⟩
    · simp only [clip,Option.bind_some,if_neg ha,reduceCtorEq,Option.some.injEq,false_iff]
      rintro ⟨rfl,hs⟩
      exact ha hs

private theorem forall_clip {t T:ℝ} (ht:t≤T) (o:Option ℝ):
    (∀s,clip T o=some s→t≤s) ↔ (∀s,o=some s→t≤s):=by
  constructor
  · intro h s hs
    by_cases hst:s≤T
    · exact h s (clip_some.mpr ⟨hs,hst⟩)
    · exact ht.trans (le_of_not_ge hst)
  · intro h s hs
    exact h s (clip_some.mp hs).1

private theorem exists_clip {t T:ℝ} (ht:t≤T) (o:Option ℝ):
    (∃s≤t,clip T o=some s) ↔ (∃s≤t,o=some s):=by
  constructor
  · rintro ⟨s,hs,ho⟩
    exact ⟨s,hs,(clip_some.mp ho).1⟩
  · rintro ⟨s,hs,ho⟩
    exact ⟨s,hs,clip_some.mpr ⟨ho,hs.trans ht⟩⟩

theorem positive_prefix {q L T H hStar Rout:ℝ} {N n:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:0≤T) (hH:H∈Icc (0:ℝ) 1) (hTH:T≤H):
    positive q L N n T hStar Rout (tags h)=clip T (positive q L N n H hStar Rout (tags h)):=by
  classical
  by_cases hn:n≤N
  · simpa only [positive,if_pos hn] using
      (sections_prefix (hStar:=hStar) (Rout:=Rout) h h3 hT hH hTH (N-n)).1
  · simp only [positive,if_neg hn,clip,Option.bind_none]

theorem outgoing_prefix {q L T H hStar Rout:ℝ} {N n:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:0≤T) (hH:H∈Icc (0:ℝ) 1) (hTH:T≤H):
    outgoing q L N n T hStar Rout (tags h)=clip T (outgoing q L N n H hStar Rout (tags h)):=by
  classical
  by_cases hn:n≤N
  · simpa only [outgoing,if_pos hn] using
      (sections_prefix (hStar:=hStar) (Rout:=Rout) h h3 hT hH hTH (N-n)).2
  · simp only [outgoing,if_neg hn,clip,Option.bind_none]

/-- Every stage at an already reached physical time agrees with its stage
on the larger horizon, including both sides of each transition. -/
theorem inStage_prefix {q L T H hStar Rout t:ℝ} {N n:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:0≤T) (hH:H∈Icc (0:ℝ) 1) (hTH:T≤H)
    (mode:Fin 2) (stage:Stage) (ht:t≤T):
    inStage q L N n T hStar Rout (tags h) mode stage t ↔
      inStage q L N n H hStar Rout (tags h) mode stage t:=by
  have hp:=positive_prefix (n:=n) (hStar:=hStar) (Rout:=Rout) h h3 hT hH hTH
  have ho:=outgoing_prefix (n:=n) (hStar:=hStar) (Rout:=Rout) h h3 hT hH hTH
  cases stage
  · simp only [inStage,hp,forall_clip ht]
  · simp only [inStage,hp,ho,exists_clip ht,forall_clip ht]
  · simp only [inStage,ho,exists_clip ht]

theorem matched_prefix {q L T H:ℝ} {N:ℕ} {hq:1<q}
    {C:BootstrapRegimeGeometry.Constants} {r:Definition41.Reference} {h:Pair q L N hq}
    (h3:3≤q) (hT:0≤T) (hH:H∈Icc (0:ℝ) 1) (hTH:T≤H)
    {turn:ℕ→Circle} (hm:Definition41.Matched C r h H turn):
    Definition41.Matched C r h T turn:=by
  refine ⟨hm.1,?_,?_⟩
  · intro n hn ts hit
    have hp:=positive_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout) h h3 hT hH hTH
    rw [hp] at hit
    exact hm.2.1 n hn ts (clip_some.mp hit).1
  · intro n hn te hit
    have ho:=outgoing_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout) h h3 hT hH hTH
    rw [ho] at hit
    exact hm.2.2 n hn te (clip_some.mp hit).1

theorem geometry_prefix {q L T H:ℝ} {N:ℕ} {hq:1<q}
    {C:BootstrapRegimeGeometry.Constants} {h:Pair q L N hq}
    {ref:ℝ→VortexState} {e:ℕ→Circle} (h3:3≤q) (hT:0≤T) (hTH:T≤H)
    (hg:BootstrapRegimeGeometry.Geometry C h H ref e):
    BootstrapRegimeGeometry.Geometry C h T ref e:=by
  refine ⟨⟨hT,hTH.trans hg.1.2⟩,hg.2.1,?_⟩
  intro mode n hn t ht
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hTH⟩
  have hs:=fun st=>(inStage_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout)
    h h3 hT hg.1 hTH mode st ht.2).mp
  obtain ⟨hage,hmacro,hpatch,hcore,hchart,harc,hpair⟩:=hg.2.2 mode n hn t htH
  refine ⟨hage,hmacro,fun st hst=>hpatch st (hs st hst),?_,?_,?_,?_⟩
  · intro hst
    exact hcore (hst.imp (hs .chart) (hs .arc))
  · exact fun hst=>hchart (hs .chart hst)
  · intro hst te hit
    have hp:=positive_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout) h h3 hT hg.1 hTH
    rw [hp] at hit
    exact harc (hs .arc hst) te (clip_some.mp hit).1
  · intro hst te hit
    have ho:=outgoing_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout) h h3 hT hg.1 hTH
    rw [ho] at hit
    exact hpair (hs .pair hst) te (clip_some.mp hit).1

theorem active_prefix {q L T H t te:ℝ} {N n:ℕ} {hq:1<q}
    {C:BootstrapRegimeGeometry.Constants} {h:Pair q L N hq}
    (h3:3≤q) (hT:0≤T) (hH:H∈Icc (0:ℝ) 1) (hTH:T≤H) (ht:t≤T)
    (ha:BootstrapRegimeComparison.Active C h T n te t):
    BootstrapRegimeComparison.Active C h H n te t:=by
  refine ⟨ha.1,?_,ha.2.2.1,?_⟩
  · have ho:=outgoing_prefix (n:=n+1) (hStar:=C.hStar) (Rout:=C.Rout) h h3 hT hH hTH
    have hit:=ha.2.1
    rw [ho] at hit
    exact (clip_some.mp hit).1
  · exact (inStage_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout)
      h h3 hT hH hTH 1 .chart ht).mp ha.2.2.2

/-- The SAME rotations, real phase paths and Wiener graphs restrict to
every earlier closed prefix. No new existential history is selected. -/
theorem regime_prefix {q L T H:ℝ} {N:ℕ} {hq:1<q}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants}
    {r:Definition41.Reference} {h:Pair q L N hq}
    (hT:0≤T) (hTH:T≤H) (hb:Definition41.Regime C B r h H):
    Definition41.Regime C B r h T:=by
  obtain ⟨h3,hvalid,turn,hm,hg,hcmp⟩:=hb
  refine ⟨h3,hvalid,turn,matched_prefix h3 hT hg.1 hTH hm,
    geometry_prefix h3 hT hTH hg,hcmp.1,?_⟩
  intro n hn
  obtain ⟨Φ,G,hAll⟩:=hcmp.2 n hn
  refine ⟨Φ,G,?_⟩
  intro te t ht ha
  exact hAll te t ⟨ht.1,ht.2.trans hTH⟩ (active_prefix h3 hT hg.1 hTH ht.2 ha)

end EulerLean.Patch.BootstrapSectionRestriction
