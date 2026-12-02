import EulerLean.Patch.BootstrapPositiveSection

/-! Section 5.1 uses every deeper donor on the same physical clock.
The ordinary first sections are searched only after the adjacent donor
enters. Iterating this fact retains each original outgoing option. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorSections
open Set Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41

variable {q L H:ℝ} {N n k:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

theorem predecessor (hg:Regime C B r h H) (hn:n<N) {tout:ℝ}
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tout) :
    ∃ts∈Icc (0:ℝ) tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
      ∃te∈Icc (0:ℝ) ts,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te := by
  have hform:=(ordinary_sections (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h)).2
  cases hit:positive q L N n H C.hStar C.Rout (tags h) with
  | none => simp [hform,hit] at hout
  | some ts =>
    obtain ⟨te,hte,he,ht,_,_,_⟩:=BootstrapPositiveSection.donor hg hn hit
    have ho:=(BootstrapFiniteSections.outgoing_iff h hg.1 hg.2.2.choose_spec.2.1.1 hn hit).mp hout
    exact ⟨ts,⟨hte.1.trans ht.1,ho.1.1⟩,rfl,te,⟨hte.1,ht.1⟩,he⟩

theorem deeper (hg:Regime C B r h H) {tin:ℝ}
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tin) (hn:n≤N) :
    ∀k≥n,k≤N→∃te∈Icc (0:ℝ) tin,outgoing q L N k H C.hStar C.Rout (tags h)=some te ∧
      ∀t≥tin,inStage q L N k H C.hStar C.Rout (tags h) 1 .pair t := by
  intro k hnk
  induction k,hnk using Nat.le_induction with
  | base =>
    intro _
    have ht:=(section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.2.2.choose_spec.2.1.1.1 (tags h) (N-n)).2 tin (by simpa only [outgoing,if_pos hn] using hout)
    exact ⟨tin,⟨ht.1,le_rfl⟩,hout,fun _ ht=>⟨rfl,tin,ht,hout⟩⟩
  | succ k _ ih =>
    intro hk
    obtain ⟨tₖ,htₖ,hkout,_⟩:=ih (Nat.le_of_succ_le hk)
    obtain ⟨ts,hts,_,te,hte,hout'⟩:=predecessor hg hk hkout
    have he:te≤tin:=hte.2.trans (hts.2.trans htₖ.2)
    exact ⟨te,⟨hte.1,he⟩,hout',fun _ ht=>⟨rfl,te,he.trans ht,hout'⟩⟩

theorem before_outgoing (hk:k≤N) {te t:ℝ}
    (hout:outgoing q L N k H C.hStar C.Rout (tags h)=some te) (ht:t∈Icc (0:ℝ) H) (hb:t<te) :
    inStage q L N k H C.hStar C.Rout (tags h) 1 .chart t ∨
      inStage q L N k H C.hStar C.Rout (tags h) 1 .arc t := by
  obtain ⟨st,hst⟩:=covers (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hk (tags h) 1 ht.1
  cases st with
  | chart => exact Or.inl hst
  | arc => exact Or.inr hst
  | pair =>
    obtain ⟨_,s,hs,he⟩:=hst
    exact (hb.not_ge ((Option.some.inj (hout.symm.trans he)).trans_le hs)).elim

end EulerLean.Patch.BootstrapDonorSections
