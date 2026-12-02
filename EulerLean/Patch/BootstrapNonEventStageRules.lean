import EulerLean.Patch.BootstrapSectionRightPersistence

/-! On a non-event contact, the actual section options fix one stage
rule for all physical queries to its right until the horizon changes.
Right persistence then gives the same rule on a genuinely larger prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNonEventStageRules
open Set Filter Euler Vortex BootstrapFinitePair BootstrapSectionTimes
open BootstrapSectionRightPersistence
open scoped Topology

private theorem future_iff {q L S t hStar Rout:ℝ} {N n:ℕ} (μ:Tags) (hn:n≤N)
    (hS:0≤S) (ht:S≤t)
    (hp:positive q L N n S hStar Rout μ≠some S)
    (ho:outgoing q L N n S hStar Rout μ≠some S) (mode:Fin 2) (st:Stage):
    inStage q L N n S hStar Rout μ mode st t↔inStage q L N n S hStar Rout μ mode st S:=by
  have pos (u:ℝ) (hu:positive q L N n S hStar Rout μ=some u):u≤S:=
    ((section_mem (q:=q) (L:=L) (hStar:=hStar) (Rout:=Rout) hS μ (N-n)).1 u
      (by simpa only [positive,if_pos hn] using hu)).2
  have out (u:ℝ) (hu:outgoing q L N n S hStar Rout μ=some u):u≤S:=
    ((section_mem (q:=q) (L:=L) (hStar:=hStar) (Rout:=Rout) hS μ (N-n)).2 u
      (by simpa only [outgoing,if_pos hn] using hu)).2
  cases st with
  | chart =>
    constructor
    · rintro (hm|⟨hkn,hpre⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨hkn,fun u hu=>ht.trans (hpre u hu)⟩
    · rintro (hm|⟨hkn,hpre⟩)
      · exact Or.inl hm
      · refine Or.inr ⟨hkn,fun u hu=>?_⟩
        exact (hp ((hu.trans (congrArg some (le_antisymm (pos u hu) (hpre u hu)))))).elim
  | arc =>
    constructor
    · rintro ⟨hm,hkn,⟨u,_,hu⟩,post⟩
      exact ⟨hm,hkn,⟨u,pos u hu,hu⟩,fun v hv=>ht.trans (post v hv)⟩
    · rintro ⟨hm,hkn,⟨u,huS,hu⟩,post⟩
      refine ⟨hm,hkn,⟨u,huS.trans ht,hu⟩,fun v hv=>?_⟩
      exact (ho (hv.trans (congrArg some (le_antisymm (out v hv) (post v hv))))).elim
  | pair =>
    constructor
    · rintro ⟨hm,u,_,hu⟩
      exact ⟨hm,u,out u hu,hu⟩
    · rintro ⟨hm,u,huS,hu⟩
      exact ⟨hm,u,huS.trans ht,hu⟩

/-- The stage at the contact is precisely the stage tested on every
new query of sufficiently close larger horizons. No analytic guard or
Regime beyond the contact is inferred by this discrete synchronization. -/
theorem eventually_same_stage {q L S hStar Rout:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (hS:S∈Icc (0:ℝ) 1)
    (hNo:∀n≤N,positive q L N n S hStar Rout (tags h)≠some S ∧
      outgoing q L N n S hStar Rout (tags h)≠some S):
    ∀ᶠH in 𝓝[Icc S (1:ℝ)] S,∀n≤N,∀(mode:Fin 2)(st:Stage)(t:ℝ),S≤t→
      (inStage q L N n H hStar Rout (tags h) mode st t↔
        inStage q L N n S hStar Rout (tags h) mode st S):=by
  filter_upwards [stages_right h h3 hS] with H same
  intro n hn mode st t ht
  exact (same n hn mode st t).trans (future_iff (tags h) hn hS.1 ht (hNo n hn).1 (hNo n hn).2 mode st)

end EulerLean.Patch.BootstrapNonEventStageRules
