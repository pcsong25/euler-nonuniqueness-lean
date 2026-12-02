import EulerLean.Patch.BootstrapNewPairGeometry
import EulerLean.Patch.BootstrapSectionTurnAtContact

/-! One set of matched physical directions on every shorter prefix
and at the newly reached sections, including simultaneous events at
different levels. New outgoing cones retain their measured incoming turn. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFirstContactDirections
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapSectionTimes BootstrapSectionTurnAtContact BootstrapChartAllowanceUniform BootstrapArcParametersAll
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology

theorem predecessor {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} (hH:0<H)
    (hn:n≤N) (out:outgoing q L N n H C.hStar C.Rout (tags h)=some H)
    (different:n<N → positive q L N n H C.hStar C.Rout (tags h)=some H → False):
    n<N ∧ ∃ts∈Ico (0:ℝ) H,positive q L N n H C.hStar C.Rout (tags h)=some ts:=by
  have ordinary:n<N:=lt_of_le_of_ne hn (fun e=>by
    subst n
    have eq:=Option.some.inj (out.symm.trans ((top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      N (tags h) (t:=0) le_rfl).2.1))
    exact hH.ne' eq)
  refine ⟨ordinary,?_⟩
  rw [(ordinary_sections ordinary (tags h)).2] at out
  cases hp:positive q L N n H C.hStar C.Rout (tags h) with
  | none =>rw [hp] at out;cases out
  | some ts =>
    have ht:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hH.le (tags h) (N-n)).1 ts
      (by simpa only [positive,if_pos hn] using hp))
    exact ⟨ts,⟨ht.1,lt_of_le_of_ne ht.2 (fun e=>different ordinary (hp.trans (congrArg some e)))⟩,rfl⟩

theorem eventually_matched {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (he:C.ε₀≤1/16):
    ∃δ>0,∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H Ccap w ε:ℝ},
      H∈Ioc (0:ℝ) 1 → ε≤δ → r.Ta+w<C.Tplus → BootstrapDonorImpulse.InitiallyZero h →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOnRegime C r h t w ε) →
      (∀n<N,positive q L N n H C.hStar C.Rout (tags h)=some H → outgoing q L N n H C.hStar C.Rout (tags h)≠some H) ∧
      ∃turn:ℕ→Circle,Matched C r h H turn ∧ (∀t∈Ico (0:ℝ) H,Matched C r h t turn) ∧
      ∀n≤N,outgoing q L N n H C.hStar C.Rout (tags h)=some H →
        ∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,H≤t → PairBounds C h (turn n*r.baseDirection) n H t:=by
  obtain ⟨δ,hδ,cone⟩:=BootstrapNewPairGeometry.eventually_at_hit h3 hr B hB hu hd ha hk hK he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [cone,BootstrapNewOutgoingState.eventually_distinct h3 hr B hu hd,
    BootstrapNewPositiveState.eventually_at_hit h3 hr B hu hd zero_lt_one] with L margin distinct incoming
  intro N hq h H Ccap w ε hH accuracy finish zero before
  have charts (s:ℝ) (hs:s∈Ico (0:ℝ) H):=And.intro (before s hs).1 (before s hs).2.1
  have separate (n:ℕ) (hn:n<N):=distinct hH hn charts
  obtain ⟨old,stable⟩:=common_before h3 hH (fun s hs=>⟨(before s hs).1.2.2.choose,(before s hs).1.2.2.choose_spec.1⟩)
  have atOut (n:ℕ) (hn:n≤N) (out:outgoing q L N n H C.hStar C.Rout (tags h)=some H):
      C.ε₀<min ‖GeneralPairs.d₁ (centers h 1 n H)‖ ‖GeneralPairs.d₂ (centers h 1 n H)‖/(8*d q L n) ∧
      ∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,H≤t → PairBounds C h (old n*r.baseDirection) n H t:=by
    obtain ⟨ord,ts,ht,hp⟩:=predecessor hH.1 hn out (fun hs hpos=>separate n hs hpos out)
    exact margin hH ord ht.2 accuracy finish zero hp out (fun s hs=>⟨(before s hs).1,(before s hs).2.2⟩)
      (Q:=old n) (fun s hs=>⟨old,stable s ⟨ht.1.trans hs.1,hs.2⟩,rfl⟩)
  obtain ⟨turn,now,same,past⟩:=patch_new h3 hH old stable (fun n hn hp=>by
    obtain ⟨θ,he,_⟩:=(incoming hH hn hp charts).1
    exact ⟨θ,he⟩) (fun n hn ho=>(atOut n hn ho).1)
  refine ⟨separate,turn,now,past,?_⟩
  intro n hn ho
  have ord:=(predecessor hH.1 hn ho (fun hs hp=>separate n hs hp ho)).1
  rw [same n (fun hp=>separate n ord hp ho)]
  exact (atOut n hn ho).2

end EulerLean.Patch.BootstrapFirstContactDirections
