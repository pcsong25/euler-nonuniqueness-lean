import EulerLean.Patch.BootstrapSectionRestriction

/-! A common original rotation on ALL prefixes strictly before contact.
The finite set of actual old hits fits inside one shorter horizon. Only
new positive sections may change the unused entries of that function. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionTurnAtContact
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes Definition41 BootstrapSectionRestriction
open scoped Topology

private theorem old_hits_near (o:Option ℝ) (S:ℝ):
    ∀ᶠH in 𝓝 S,∀u,o=some u→u<S→u≤H:=by
  cases o with
  | none =>exact Eventually.of_forall (fun _ _ hu _=>by cases hu)
  | some u =>
    by_cases hu:u<S
    · filter_upwards [Ici_mem_nhds hu] with H hH
      intro v hv _
      exact (Option.some.inj hv) ▸ hH
    · exact Eventually.of_forall (fun _ v hv hvS=>by
        have he:u=v:=Option.some.inj hv
        exact (hu (he ▸ hvS)).elim)

/-- One old Matched function works on EVERY earlier prefix, without a
phase choice at contact or a future outgoing length assumption. -/
theorem common_before {q L S:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {r:Reference} (h3:3≤q) (hS:S∈Ioc (0:ℝ) 1)
    (before:∀H∈Ico (0:ℝ) S,∃turn,Matched C r h H turn):
    ∃turn,∀H∈Ico (0:ℝ) S,Matched C r h H turn:=by
  let _:=right_nhdsWithin_Ico_neBot hS.1
  have each (n:Fin (N+1)):∀ᶠH in 𝓝 S,
      (∀u,positive q L N n S C.hStar C.Rout (tags h)=some u→u<S→u≤H) ∧
      (∀u,outgoing q L N n S C.hStar C.Rout (tags h)=some u→u<S→u≤H):=
    (old_hits_near _ S).and (old_hits_near _ S)
  have near:∀ᶠH in 𝓝[Ico (0:ℝ) S] S,∀n:Fin (N+1),
      (∀u,positive q L N n S C.hStar C.Rout (tags h)=some u→u<S→u≤H) ∧
      (∀u,outgoing q L N n S C.hStar C.Rout (tags h)=some u→u<S→u≤H):=
    mem_nhdsWithin_of_mem_nhds (eventually_all.mpr each)
  have self:∀ᶠH in 𝓝[Ico (0:ℝ) S] S,H∈Ico (0:ℝ) S:=self_mem_nhdsWithin
  obtain ⟨H0,hH0,old⟩:=(self.and near).exists
  obtain ⟨turn,hm⟩:=before H0 hH0
  refine ⟨turn,?_⟩
  intro H hH
  refine ⟨hm.1,?_,?_⟩
  · intro n hn ts hit
    have small:=positive_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout) h h3 hH.1 ⟨hS.1.le,hS.2⟩ hH.2.le
    have reached:positive q L N n S C.hStar C.Rout (tags h)=some ts ∧ ts≤H:=
      clip_some.mp (small.symm.trans hit)
    have earlier:= (old ⟨n,by omega⟩).1 ts reached.1 (reached.2.trans_lt hH.2)
    have atOld:positive q L N n H0 C.hStar C.Rout (tags h)=some ts:=
      (positive_prefix h h3 hH0.1 ⟨hS.1.le,hS.2⟩ hH0.2.le).trans (clip_some.mpr ⟨reached.1,earlier⟩)
    exact hm.2.1 n hn ts atOld
  · intro n hn tout hit
    have small:=outgoing_prefix (n:=n) (hStar:=C.hStar) (Rout:=C.Rout) h h3 hH.1 ⟨hS.1.le,hS.2⟩ hH.2.le
    have reached:outgoing q L N n S C.hStar C.Rout (tags h)=some tout ∧ tout≤H:=
      clip_some.mp (small.symm.trans hit)
    have earlier:= (old ⟨n,by omega⟩).2 tout reached.1 (reached.2.trans_lt hH.2)
    have atOld:outgoing q L N n H0 C.hStar C.Rout (tags h)=some tout:=
      (outgoing_prefix h h3 hH0.1 ⟨hS.1.le,hS.2⟩ hH0.2.le).trans (clip_some.mpr ⟨reached.1,earlier⟩)
    exact hm.2.2 n hn tout atOld

/-- Patch ONLY the unused entries belonging to new positive sections.
The physical reconstruction and new outgoing floor are supplied by the
genuine endpoint estimates. Every earlier matched value is retained. -/
theorem patch_new {q L S:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {r:Reference} (h3:3≤q) (hS:S∈Ioc (0:ℝ) 1)
    (old:ℕ→Circle) (past:∀H∈Ico (0:ℝ) S,Matched C r h H old)
    (atPositive:∀n<N,positive q L N n S C.hStar C.Rout (tags h)=some S→
      let γ:=(HierarchySourceCurrentWeightedDefectC1.axes q L n (tags h 1) S).1
      ∃θ:ℝ,γ=Reconstruction.fromSaddle (Intrinsic.A γ.1 γ.2) (ActualSaddle.U γ.1 γ.2) (ActualSaddle.V γ.1 γ.2) θ)
    (atOutgoing:∀n≤N,outgoing q L N n S C.hStar C.Rout (tags h)=some S→
      C.ε₀<min ‖GeneralPairs.d₁ (centers h 1 n S)‖ ‖GeneralPairs.d₂ (centers h 1 n S)‖/(8*d q L n)):
    ∃turn,Matched C r h S turn ∧
      (∀n,positive q L N n S C.hStar C.Rout (tags h)≠some S→turn n=old n) ∧
      ∀H∈Ico (0:ℝ) S,Matched C r h H turn:=by
  classical
  let turn:=fun n:ℕ=>if hit:n<N ∧ positive q L N n S C.hStar C.Rout (tags h)=some S then
    Circle.exp (atPositive n hit.1 hit.2).choose else old n
  have same (n:ℕ) (hn:positive q L N n S C.hStar C.Rout (tags h)≠some S):turn n=old n:=
    dif_neg (fun ht=>hn ht.2)
  have top:turn N=old N:=dif_neg (fun ht=>(Nat.lt_irrefl N) ht.1)
  have oldTop:= (past 0 ⟨le_rfl,hS.1⟩).1
  have matchedPast (H:ℝ) (hH:H∈Ico (0:ℝ) S):Matched C r h H turn:=by
    have previous:=past H hH
    refine ⟨by simpa only [top] using previous.1,?_,previous.2.2⟩
    intro n hn ts hit
    have reached:=clip_some.mp ((positive_prefix h h3 hH.1 ⟨hS.1.le,hS.2⟩ hH.2.le).symm.trans hit)
    have hNo:positive q L N n S C.hStar C.Rout (tags h)≠some S:=by
      intro he
      have hts:ts=S:=Option.some.inj (reached.1.symm.trans he)
      exact hH.2.not_ge (hts ▸ reached.2)
    obtain ⟨θ,hrec,hturn⟩:=previous.2.1 n hn ts hit
    exact ⟨θ,hrec,(same n hNo).trans hturn⟩
  refine ⟨turn,?_,same,matchedPast⟩
  refine ⟨by simpa only [top] using oldTop,?_,?_⟩
  · intro n hn ts hit
    by_cases eq:ts=S
    · subst ts
      have entry:=atPositive n hn hit
      exact ⟨entry.choose,entry.choose_spec,dif_pos ⟨hn,hit⟩⟩
    · have ht:ts∈Icc (0:ℝ) S:=
        (section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hS.1.le (tags h) (N-n)).1 ts
          (by simpa only [positive,if_pos hn.le] using hit)
      have hlt:ts<S:=lt_of_le_of_ne ht.2 eq
      let H:=(ts+S)/2
      have hH:H∈Ico (0:ℝ) S:=⟨by dsimp only [H];linarith only [ht.1,hS.1],by dsimp only [H];linarith only [hlt]⟩
      have hitH:positive q L N n H C.hStar C.Rout (tags h)=some ts:=
        (positive_prefix h h3 hH.1 ⟨hS.1.le,hS.2⟩ hH.2.le).trans
          (clip_some.mpr ⟨hit,by dsimp only [H];linarith only [hlt]⟩)
      exact (matchedPast H hH).2.1 n hn ts hitH
  · intro n hn tout hit
    by_cases eq:tout=S
    · subst tout
      exact atOutgoing n hn hit
    · have ht:tout∈Icc (0:ℝ) S:=
        (section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hS.1.le (tags h) (N-n)).2 tout
          (by simpa only [outgoing,if_pos hn] using hit)
      have hlt:tout<S:=lt_of_le_of_ne ht.2 eq
      let H:=(tout+S)/2
      have hH:H∈Ico (0:ℝ) S:=⟨by dsimp only [H];linarith only [ht.1,hS.1],by dsimp only [H];linarith only [hlt]⟩
      have hitH:outgoing q L N n H C.hStar C.Rout (tags h)=some tout:=
        (outgoing_prefix h h3 hH.1 ⟨hS.1.le,hS.2⟩ hH.2.le).trans
          (clip_some.mpr ⟨hit,by dsimp only [H];linarith only [hlt]⟩)
      exact (matchedPast H hH).2.2 n hn tout hitH

end EulerLean.Patch.BootstrapSectionTurnAtContact
