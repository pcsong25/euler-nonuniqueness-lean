import EulerLean.Patch.BootstrapNewSectionPatch

/-! All stage allowances at an arbitrary positive physical contact.
The only event exclusion is the genuine impossibility of a positive and
outgoing first section at the same level/time, proved by the source geometry. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAllContactPatch
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapSectionRestriction BootstrapChartAllowanceUniform BootstrapStaticCompatibility
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

private theorem quantity_limit {a S A:ℝ} (h3:3≤q) (ha:0≤a) (haS:a<S) (hS:S≤1)
    (mode:Fin 2) (n:ℕ) (i:Fin 4)
    (bound:∀t∈Ico a S,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h mode n i t)≤A):
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n) (tags h mode n i S)≤A:=by
  have cl:S∈closure (Ico a S):=by rw [closure_Ico haS.ne];exact ⟨haS.le,le_rfl⟩
  have sub:Ico a S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ha.trans ht.1,ht.2.le.trans hS⟩
  exact ContinuousWithinAt.closure_le cl (((BootstrapNativePatchContinuity.quantity_continuous h h3 mode n i)
    S ⟨ha.trans haS.le,hS⟩).mono sub) continuousWithinAt_const bound

/-- The real earlier positive section for a NEW outgoing hit. The
non-simultaneity input is an actual source-geometric event fact. -/
theorem outgoing_has_past_positive {S:ℝ} {n:ℕ} (hn:n<N)
    (hit:outgoing q L N n S C.hStar C.Rout (tags h)=some S)
    (distinct:¬(positive q L N n S C.hStar C.Rout (tags h)=some S ∧
      outgoing q L N n S C.hStar C.Rout (tags h)=some S)):
    ∃ts<S,positive q L N n S C.hStar C.Rout (tags h)=some ts:=by
  have original:=hit
  rw [(ordinary_sections hn (tags h)).2] at hit
  cases hp:positive q L N n S C.hStar C.Rout (tags h) with
  | none =>rw [hp] at hit;cases hit
  | some ts =>
    have hf:first (shapeRadius q L n (tags h)) ts S C.Rout=some S:=by
      simpa only [hp,Option.bind_some] using hit
    have hle:ts≤S:=(first_mem hf).1
    refine ⟨ts,lt_of_le_of_ne hle ?_,rfl⟩
    intro eq
    exact distinct ⟨eq ▸ hp,original⟩

/-- Genuine chart/arc/pair estimates on earlier regimes give the
improved cap of EVERY stage at the contact, including both stages at a
new section. No current Regime or desired endpoint cap is assumed. -/
theorem quantity_at_contact {S Ccap Rpair CpRaw Cgrow E:ℝ}
    (h3:3≤q) (hC:C.positive) (hArcCap:C.Crot≤C.Carc) (hPairCap:C.Carc≤C.Cpair)
    (hS:S∈Ioc (0:ℝ) 1)
    (distinct:∀n<N,¬(positive q L N n S C.hStar C.Rout (tags h)=some S ∧
      outgoing q L N n S C.hStar C.Rout (tags h)=some S))
    (before:∀H∈Ico (0:ℝ) S,Regime C B r h H ∧ Outputs C B h H Ccap ∧ ArcOutput C r h H ∧
      Proposition44.PairOutput C r h H Rpair CpRaw Cgrow E)
    (mode:Fin 2) {n:ℕ} (hn:n≤N) (st:Stage)
    (hs:inStage q L N n S C.hStar C.Rout (tags h) mode st S) (i:Fin 4):
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n) (tags h mode n i S)≤C.patchAllowance st:=by
  have unit:S∈Icc (0:ℝ) 1:=⟨hS.1.le,hS.2⟩
  cases st with
  | chart =>
    apply quantity_limit h3 le_rfl hS.1 hS.2 mode n i
    intro t ht
    have past:inStage q L N n S C.hStar C.Rout (tags h) mode .chart t:=by
      rcases hs with hm|⟨hkn,hpre⟩
      · exact Or.inl hm
      · exact Or.inr ⟨hkn,fun u hu=>ht.2.le.trans (hpre u hu)⟩
    have stage:=(inStage_prefix h h3 ht.1 unit ht.2.le mode .chart le_rfl).mpr past
    exact (((before t ht).2.1.1 ⟨ht.1,le_rfl⟩ hn mode stage).1 t ⟨ht.1,le_rfl⟩).1 i
  | arc =>
    obtain ⟨rfl,hkn,⟨ts,hts,hit⟩,post⟩:=hs
    rcases hts.lt_or_eq with old|eq
    · have ts0:0≤ts:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hS.1.le
        (tags h) (N-n)).1 ts (by simpa only [positive,if_pos hn] using hit)).1
      apply quantity_limit h3 ts0 old hS.2 1 n i
      intro t ht
      have stage:inStage q L N n t C.hStar C.Rout (tags h) 1 .arc t:=
        (inStage_prefix h h3 (ts0.trans ht.1) unit ht.2.le 1 .arc le_rfl).mpr
          ⟨rfl,hkn,⟨ts,ht.1,hit⟩,fun u hu=>ht.2.le.trans (post u hu)⟩
      obtain ⟨_,_,_,_,caps,_,_⟩:=(before t ⟨ts0.trans ht.1,ht.2⟩).2.2.1 t ⟨ts0.trans ht.1,le_rfl⟩ n stage
      exact (caps i).1
    · subst ts
      exact ((BootstrapNewSectionPatch.at_positive h3 hC hArcCap hS hkn hit
        (fun H ht=>(before H ht).2.1)).1 i).trans hArcCap
  | pair =>
    obtain ⟨rfl,tout,hto,hit⟩:=hs
    rcases hto.lt_or_eq with old|eq
    · have to0:0≤tout:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hS.1.le
        (tags h) (N-n)).2 tout (by simpa only [outgoing,if_pos hn] using hit)).1
      apply quantity_limit h3 to0 old hS.2 1 n i
      intro t ht
      have hitT:outgoing q L N n t C.hStar C.Rout (tags h)=some tout:=
        (outgoing_prefix h h3 (to0.trans ht.1) unit ht.2.le).trans (clip_some.mpr ⟨hit,ht.1⟩)
      obtain ⟨reg,_,_,pairs⟩:=before t ⟨to0.trans ht.1,ht.2⟩
      exact (((pairs n hn tout hitT _ reg.2.2.choose_spec.1).1 t ⟨ht.1,le_rfl⟩).1 i).1
    · subst tout
      have hkn:n<N:=by
        rcases lt_or_eq_of_le hn with lt|rfl
        · exact lt
        · have hz:outgoing q L n n S C.hStar C.Rout (tags h)=some 0:=
            (top_pair n (tags h) hS.1.le).2.1
          exact (hS.1.ne' (Option.some.inj (hit.symm.trans hz))).elim
      obtain ⟨ts,hts,hpos⟩:=outgoing_has_past_positive hkn hit (distinct n hkn)
      exact ((BootstrapNewSectionPatch.at_outgoing h3 hC hPairCap hS hkn hts hpos hit
        (fun H ht=>(before H ht).2.2.1)).1 i).trans hPairCap

end EulerLean.Patch.BootstrapAllContactPatch
