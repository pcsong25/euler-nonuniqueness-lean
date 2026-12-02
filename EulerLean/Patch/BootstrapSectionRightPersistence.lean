import EulerLean.Patch.BootstrapSectionRestriction

/-! Right persistence of the actual first sections as the physical
horizon is enlarged. It uses the original observable continuity, never
an assumed continuous hit-time selector or a transverse slope. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionRightPersistence
open Set Filter Euler Vortex BootstrapFinitePair BootstrapSectionTimes BootstrapSectionRestriction
open scoped Topology

private theorem first_right {F:ℝ→ℝ} {a T level:ℝ} (ha:0≤a)
    (hT:T∈Icc a 1) (hc:ContinuousOn F (Icc (0:ℝ) 1)):
    ∃ε>0,∀H∈Icc T (min 1 (T+ε)),first F a H level=first F a T level:=by
  classical
  cases hs:first F a T level with
  | some t =>
    refine ⟨1,zero_lt_one,?_⟩
    intro H hH
    have he:=first_prefix (level:=level) hH.1 (hc.mono (Icc_subset_Icc ha (hH.2.trans (min_le_left _ _))))
    rw [hs] at he
    exact (clip_some.mp he.symm).1
  | none =>
    have hn:=first_eq_none.mp hs
    have hNe:F T≠level:=hn T ⟨hT.1,le_rfl⟩
    have hN:({level}ᶜ:Set ℝ)∈𝓝 (F T):=isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hNe)
    have hE:∀ᶠu in 𝓝[Icc (0:ℝ) 1] T,F u≠level:=(hc T ⟨ha.trans hT.1,hT.2⟩).eventually hN
    obtain ⟨ε,hε,hAll⟩:=Metric.mem_nhdsWithin_iff.mp hE
    refine ⟨ε/2,half_pos hε,?_⟩
    intro H hH
    refine first_eq_none.mpr ?_
    intro u hu
    by_cases huT:u≤T
    · exact hn u ⟨hu.1,huT⟩
    · have hTu:T≤u:=(lt_of_not_ge huT).le
      have hBall:u∈Metric.ball T ε:=by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hTu)]
        have hUp:=hH.2.trans (min_le_right _ _)
        linarith only [hu.2,hUp,half_lt_self hε]
      exact hAll ⟨hBall,⟨ha.trans hu.1,hu.2.trans (hH.2.trans (min_le_left _ _))⟩⟩

private theorem bind_right {F:ℝ→ℝ} {T level:ℝ} (hT:T∈Icc (0:ℝ) 1)
    (hc:ContinuousOn F (Icc (0:ℝ) 1)) (o:Option ℝ)
    (ho:∀a,o=some a→a∈Icc (0:ℝ) T):
    ∃ε>0,∀H∈Icc T (min 1 (T+ε)),
      o.bind (fun a=>first F a H level)=o.bind (fun a=>first F a T level):=by
  cases he:o with
  | none =>exact ⟨1,zero_lt_one,fun _ _=>rfl⟩
  | some a =>
    have ha:=ho a he
    obtain ⟨ε,hε,hAll⟩:=first_right (level:=level) ha.1 ⟨ha.2,hT.2⟩ hc
    exact ⟨ε,hε,fun H hH=>hAll H hH⟩

/-- Every finite recursively measured section remains the identical
Option value on a genuine right neighborhood of the current horizon. -/
theorem sections_right {q L T hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:T∈Icc (0:ℝ) 1) (k:ℕ):
    ∃ε>0,∀H∈Icc T (min 1 (T+ε)),
      sections q L N H hStar Rout (tags h) k=sections q L N T hStar Rout (tags h) k:=by
  classical
  induction k with
  | zero =>exact ⟨1,zero_lt_one,fun _ _=>rfl⟩
  | succ k ih =>
    let n:=N-(k+1)
    obtain ⟨ε,hε,hRec⟩:=ih
    obtain ⟨εp,hεp,hPos⟩:=bind_right (level:=hStar) hT
      (BootstrapFiniteSections.monitors_continuous h h3 n).1
      (sections q L N T hStar Rout (tags h) k).2
      (fun a ha=>(section_mem hT.1 (tags h) k).2 a ha)
    obtain ⟨εo,hεo,hOut⟩:=bind_right (level:=Rout) hT
      (BootstrapFiniteSections.monitors_continuous h h3 n).2
      (sections q L N T hStar Rout (tags h) (k+1)).1
      (fun a ha=>(section_mem hT.1 (tags h) (k+1)).1 a ha)
    let e:=min ε (min εp εo)
    have he:0<e:=lt_min hε (lt_min hεp hεo)
    refine ⟨e,he,?_⟩
    intro H hH
    have hWithin {r:ℝ} (hr:e≤r):H∈Icc T (min 1 (T+r)):=
      ⟨hH.1,hH.2.trans (min_le_min_left _ (by linarith only [hr]:T+e≤T+r))⟩
    have hR:=hRec H (hWithin (min_le_left _ _))
    have hP:(sections q L N H hStar Rout (tags h) (k+1)).1=
        (sections q L N T hStar Rout (tags h) (k+1)).1:=by
      change (sections q L N H hStar Rout (tags h) k).2.bind
        (fun a=>first (MaterialCombinedGeometricStop.physicalDifference q L n (tags h)) a H hStar)=_
      rw [hR]
      exact hPos H (hWithin ((min_le_right _ _).trans (min_le_left _ _)))
    apply Prod.ext hP
    change (sections q L N H hStar Rout (tags h) (k+1)).1.bind
      (fun a=>first (shapeRadius q L n (tags h)) a H Rout)=_
    rw [hP]
    exact hOut H (hWithin ((min_le_right _ _).trans (min_le_right _ _)))

/-- One right neighborhood preserves ALL actual section times of the
finite hierarchy simultaneously, including the finest time zero. -/
theorem all_sections_right {q L T hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:T∈Icc (0:ℝ) 1):
    ∀ᶠH in 𝓝[Icc T 1] T,∀n≤N,
      positive q L N n H hStar Rout (tags h)=positive q L N n T hStar Rout (tags h) ∧
      outgoing q L N n H hStar Rout (tags h)=outgoing q L N n T hStar Rout (tags h):=by
  have hOne (n:Fin (N+1)):
      ∀ᶠH in 𝓝[Icc T 1] T,
      positive q L N n H hStar Rout (tags h)=positive q L N n T hStar Rout (tags h) ∧
      outgoing q L N n H hStar Rout (tags h)=outgoing q L N n T hStar Rout (tags h):=by
    obtain ⟨ε,hε,hAll⟩:=sections_right (hStar:=hStar) (Rout:=Rout) h h3 hT (N-n)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right T hε))] with H hH hHi
    have hs:=hAll H ⟨hH.1,le_min hH.2 hHi.le⟩
    have hn:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
    simpa only [positive,outgoing,if_pos hn] using
      And.intro (congrArg Prod.fst hs) (congrArg Prod.snd hs)
  filter_upwards [eventually_all.mpr hOne] with H hH
  intro n hn
  exact hH ⟨n,by omega⟩

/-- The SAME retained direction function remains matched on that
right neighborhood; there is no new existential rotation choice. -/
theorem matched_right {q L T:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {r:Definition41.Reference} {turn:ℕ→Circle}
    (h3:3≤q) (hT:T∈Icc (0:ℝ) 1) (hm:Definition41.Matched C r h T turn):
    ∀ᶠH in 𝓝[Icc T 1] T,Definition41.Matched C r h H turn:=by
  filter_upwards [all_sections_right (hStar:=C.hStar) (Rout:=C.Rout) h h3 hT] with H he
  refine ⟨hm.1,?_,?_⟩
  · intro n hn ts hit
    rw [(he n hn.le).1] at hit
    exact hm.2.1 n hn ts hit
  · intro n hn te hit
    rw [(he n hn).2] at hit
    exact hm.2.2 n hn te hit

/-- The stage RULES use the same reached section times on the extended
horizon. This statement asserts no geometric estimate outside a regime. -/
theorem stages_right {q L T hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:T∈Icc (0:ℝ) 1):
    ∀ᶠH in 𝓝[Icc T 1] T,∀n≤N,∀(mode:Fin 2)(st:Stage)(t:ℝ),
      inStage q L N n H hStar Rout (tags h) mode st t ↔
        inStage q L N n T hStar Rout (tags h) mode st t:=by
  filter_upwards [all_sections_right (hStar:=hStar) (Rout:=Rout) h h3 hT] with H he
  intro n hn mode st t
  cases st <;> simp only [inStage,(he n hn).1,(he n hn).2]

/-- Below the physical endpoint this gives a genuinely longer horizon
with every original measured section retained simultaneously. -/
theorem exists_extension {q L T hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hT:T∈Ico (0:ℝ) 1):
    ∃H,T<H ∧ H≤1 ∧ ∀n≤N,
      positive q L N n H hStar Rout (tags h)=positive q L N n T hStar Rout (tags h) ∧
      outgoing q L N n H hStar Rout (tags h)=outgoing q L N n T hStar Rout (tags h):=by
  have hE:=all_sections_right (hStar:=hStar) (Rout:=Rout) h h3 ⟨hT.1,hT.2.le⟩
  obtain ⟨ε,hε,hAll⟩:=Metric.mem_nhdsWithin_iff.mp hE
  let d:=min (ε/2) ((1-T)/2)
  have hd:0<d:=lt_min (half_pos hε) (half_pos (sub_pos.mpr hT.2))
  have hUp:T+d≤1:=by linarith only [min_le_right (ε/2) ((1-T)/2),hT.2]
  refine ⟨T+d,lt_add_of_pos_right T hd,hUp,hAll ⟨?_,⟨(lt_add_of_pos_right T hd).le,hUp⟩⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

end EulerLean.Patch.BootstrapSectionRightPersistence
