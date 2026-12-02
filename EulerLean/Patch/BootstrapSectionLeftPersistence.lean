import EulerLean.Patch.BootstrapSectionRestriction

/-! At an accidental boundary there is no newly reached prescribed
section. All old hit times are strictly earlier, so the finite section
rules agree on a genuine left neighborhood of the boundary. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionLeftPersistence
open Set Filter Euler Vortex BootstrapFinitePair BootstrapSectionTimes BootstrapSectionRestriction
open scoped Topology

private theorem clip_near {S:ℝ} (o:Option ℝ) (hmem:∀t,o=some t→t≤S) (hNo:o≠some S):
    ∀ᶠH in 𝓝 S,clip H o=o:=by
  classical
  cases he:o with
  | none =>exact Eventually.of_forall (fun _=>rfl)
  | some t =>
    have ht:t<S:=lt_of_le_of_ne (hmem t he) (by
      intro hEq
      apply hNo
      simpa only [hEq] using he)
    filter_upwards [Ici_mem_nhds ht] with H hH
    simp only [clip,Option.bind_some]
    exact if_pos (show t≤H from hH)

/-- No new section AT S is exactly the exceptional event excluded from
an accidental-boundary argument. All other section data persist from the
left, with no transversality or monotone-observable assumption. -/
theorem all_sections_left {q L S hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hS:S∈Icc (0:ℝ) 1)
    (hNo:∀n≤N,positive q L N n S hStar Rout (tags h)≠some S ∧
      outgoing q L N n S hStar Rout (tags h)≠some S):
    ∀ᶠH in 𝓝[Icc (0:ℝ) S] S,∀n≤N,
      positive q L N n H hStar Rout (tags h)=positive q L N n S hStar Rout (tags h) ∧
      outgoing q L N n H hStar Rout (tags h)=outgoing q L N n S hStar Rout (tags h):=by
  have hOne (n:Fin (N+1)):
      ∀ᶠH in 𝓝[Icc (0:ℝ) S] S,
      positive q L N n H hStar Rout (tags h)=positive q L N n S hStar Rout (tags h) ∧
      outgoing q L N n H hStar Rout (tags h)=outgoing q L N n S hStar Rout (tags h):=by
    have hn:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
    have hp:∀t,positive q L N n S hStar Rout (tags h)=some t→t≤S:=by
      intro t ht
      exact ((section_mem (q:=q) (L:=L) (hStar:=hStar) (Rout:=Rout) hS.1 (tags h) (N-n)).1 t
        (by simpa only [positive,if_pos hn] using ht)).2
    have ho:∀t,outgoing q L N n S hStar Rout (tags h)=some t→t≤S:=by
      intro t ht
      exact ((section_mem (q:=q) (L:=L) (hStar:=hStar) (Rout:=Rout) hS.1 (tags h) (N-n)).2 t
        (by simpa only [outgoing,if_pos hn] using ht)).2
    have ep:=clip_near _ hp (hNo n hn).1
    have eo:=clip_near _ ho (hNo n hn).2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ep,
      mem_nhdsWithin_of_mem_nhds eo] with H hH hp' ho'
    exact ⟨(positive_prefix (n:=n) (hStar:=hStar) (Rout:=Rout) h h3 hH.1 hS hH.2).trans hp',
      (outgoing_prefix (n:=n) (hStar:=hStar) (Rout:=Rout) h h3 hH.1 hS hH.2).trans ho'⟩
  filter_upwards [eventually_all.mpr hOne] with H hH
  exact fun n hn=>hH ⟨n,by omega⟩

/-- Away from a newly reached event, the literal stage rules on every
nearby earlier horizon are the SAME rules, for every physical query. -/
theorem stages_left {q L S hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hS:S∈Icc (0:ℝ) 1)
    (hNo:∀n≤N,positive q L N n S hStar Rout (tags h)≠some S ∧
      outgoing q L N n S hStar Rout (tags h)≠some S):
    ∀ᶠH in 𝓝[Icc (0:ℝ) S] S,∀n≤N,∀(mode:Fin 2)(st:Stage)(t:ℝ),
      inStage q L N n H hStar Rout (tags h) mode st t ↔
        inStage q L N n S hStar Rout (tags h) mode st t:=by
  filter_upwards [all_sections_left h h3 hS hNo] with H he
  intro n hn mode st t
  cases st <;> simp only [inStage,(he n hn).1,(he n hn).2]

/-- Every stage present at a non-event contact is already present at
the endpoints of sufficiently close earlier physical prefixes. -/
theorem stage_at_left {q L S hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hS:S∈Icc (0:ℝ) 1)
    (hNo:∀n≤N,positive q L N n S hStar Rout (tags h)≠some S ∧
      outgoing q L N n S hStar Rout (tags h)≠some S):
    ∀ᶠt in 𝓝[Icc (0:ℝ) S] S,∀n≤N,∀(mode:Fin 2)(st:Stage),
      inStage q L N n S hStar Rout (tags h) mode st S →
        inStage q L N n t hStar Rout (tags h) mode st t:=by
  filter_upwards [all_sections_left h h3 hS hNo,self_mem_nhdsWithin] with t he ht
  intro n hn mode st hs
  have hp:∀u,positive q L N n S hStar Rout (tags h)=some u→u≤t:=by
    intro u hu
    have hc:clip t (positive q L N n S hStar Rout (tags h))=some u:=
      (positive_prefix (n:=n) (hStar:=hStar) (Rout:=Rout) h h3 ht.1 hS ht.2).symm.trans
      ((he n hn).1.trans hu)
    exact (clip_some.mp hc).2
  have ho:∀u,outgoing q L N n S hStar Rout (tags h)=some u→u≤t:=by
    intro u hu
    have hc:clip t (outgoing q L N n S hStar Rout (tags h))=some u:=
      (outgoing_prefix (n:=n) (hStar:=hStar) (Rout:=Rout) h h3 ht.1 hS ht.2).symm.trans
      ((he n hn).2.trans hu)
    exact (clip_some.mp hc).2
  have hs':inStage q L N n S hStar Rout (tags h) mode st t:=by
    cases st with
    | chart =>
      rcases hs with hm|⟨hn',hpre⟩
      · exact Or.inl hm
      · exact Or.inr ⟨hn',fun u hu=>ht.2.trans (hpre u hu)⟩
    | arc =>
      obtain ⟨hm,hn',⟨u,_,hu⟩,hpost⟩:=hs
      exact ⟨hm,hn',⟨u,hp u hu,hu⟩,fun v hv=>ht.2.trans (hpost v hv)⟩
    | pair =>
      obtain ⟨hm,u,_,hu⟩:=hs
      exact ⟨hm,u,ho u hu,hu⟩
  cases st <;> simpa only [inStage,(he n hn).1,(he n hn).2] using hs'

/-- A direction already realized on earlier prefixes remains matched
AT a non-event boundary. No new rotation is chosen at a section. -/
theorem matched_at_boundary {q L S:ℝ} {N:ℕ} {hq:1<q}
    {h:Pair q L N hq} {C:BootstrapRegimeGeometry.Constants} {r:Definition41.Reference}
    (h3:3≤q) (hS:S∈Ioc (0:ℝ) 1)
    (hNo:∀n≤N,positive q L N n S C.hStar C.Rout (tags h)≠some S ∧
      outgoing q L N n S C.hStar C.Rout (tags h)≠some S)
    (hBelow:∀H∈Ico (0:ℝ) S,∃turn,Definition41.Matched C r h H turn):
    ∃turn,Definition41.Matched C r h S turn:=by
  let _:=right_nhdsWithin_Ico_neBot hS.1
  have near:∀ᶠH in 𝓝[Ico (0:ℝ) S] S,∀n≤N,
      positive q L N n H C.hStar C.Rout (tags h)=positive q L N n S C.hStar C.Rout (tags h) ∧
      outgoing q L N n H C.hStar C.Rout (tags h)=outgoing q L N n S C.hStar C.Rout (tags h):=
    (all_sections_left h h3 ⟨hS.1.le,hS.2⟩ hNo).filter_mono
      (nhdsWithin_mono _ Ico_subset_Icc_self)
  have hSelf:∀ᶠH in 𝓝[Ico (0:ℝ) S] S,H∈Ico (0:ℝ) S:=self_mem_nhdsWithin
  obtain ⟨H,hH,he⟩:=(hSelf.and near).exists
  obtain ⟨turn,hm⟩:=hBelow H hH
  refine ⟨turn,hm.1,?_,?_⟩
  · intro n hn ts hit
    rw [←(he n hn.le).1] at hit
    exact hm.2.1 n hn ts hit
  · intro n hn te hit
    rw [←(he n hn).2] at hit
    exact hm.2.2 n hn te hit

end EulerLean.Patch.BootstrapSectionLeftPersistence
