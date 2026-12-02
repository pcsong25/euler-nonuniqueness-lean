import EulerLean.Patch.BootstrapSectionRightPersistence
import EulerLean.Patch.BootstrapInitialSections

/-! Before the first ordinary crossing, the original recursive sections
put every quiet level and ordinary triggered level in its chart. Only
the finest triggered level is in the pair stage and its outgoing time is zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialStageNeighborhood
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeComparison Definition41
open scoped Topology
variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {C:BootstrapRegimeGeometry.Constants}

def BeforeCrossing (C:BootstrapRegimeGeometry.Constants) (h:Pair q L N hq) (H:ℝ):Prop:=
  ∀n<N,positive q L N n H C.hStar C.Rout (tags h)=none ∧ outgoing q L N n H C.hStar C.Rout (tags h)=none

theorem near_zero {B ψ:ℝ} {v:VortexState} (hp:Prepared h B v ψ) (h3:3≤q) (hh:0<C.hStar):
    ∀ᶠH in 𝓝[Icc (0:ℝ) 1] 0,BeforeCrossing C h H:=by
  filter_upwards [BootstrapSectionRightPersistence.all_sections_right (hStar:=C.hStar) (Rout:=C.Rout) h h3
    (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)] with H retained
  intro n hn
  have original:=BootstrapInitialSections.ordinary (Rout:=C.Rout) hp h3 hh hn
  exact ⟨(retained n hn.le).1.trans original.1,(retained n hn.le).2.trans original.2⟩

theorem rules (old:BeforeCrossing C h H) (hn:n≤N) (m:Fin 2) {t:ℝ} (ht:0≤t):
    let atStage:=inStage q L N n H C.hStar C.Rout (tags h) m
    (atStage .chart t ↔ m=0 ∨ n<N) ∧ ¬atStage .arc t ∧ (atStage .pair t ↔ m=1 ∧ n=N):=by
  rcases lt_or_eq_of_le hn with lower|rfl
  · obtain ⟨a,b⟩:=old n lower
    simp [inStage,a,b,lower,lower.ne]
  · have z:=top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) n (tags h) ht
    simp [inStage,z.1,z.2.1,ht]

theorem donor {te t:ℝ} (old:BeforeCrossing C h H) (active:Active C h H n te t):n+1=N ∧ te=0:=by
  have hit:=active.2.1
  rcases lt_or_eq_of_le (show n+1≤N from active.1) with lower|top
  · rw [(old (n+1) lower).2] at hit
    contradiction
  · rw [top,(top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) N (tags h) (le_refl (0:ℝ))).2.1] at hit
    exact ⟨top,(Option.some.inj hit).symm⟩

end EulerLean.Patch.BootstrapInitialStageNeighborhood
