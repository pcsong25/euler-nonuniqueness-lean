import EulerLean.Patch.BootstrapFiniteSections
import EulerLean.Patch.Definition41

/-! The genuine quiet shooting-face alternative. At a contact the
literal original quiet bound either attains equality, or every quiet
level has a strict common physical neighborhood. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapQuietFaceAlternative
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference}

def Face (C:Constants) (h:Pair q L N hq) (T:ℝ):Prop:=
  ∃n≤N,|unstable q L n (tags h 0) T|=C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2)

private theorem continuous_quiet (h:Pair q L N hq) (h3:3≤q) (n:ℕ):
    ContinuousOn (fun t=>|unstable q L n (tags h 0) t|) (Icc (0:ℝ) 1):=
  (ContinuousUnstableObservable.continuous_value.comp_continuousOn
    (BootstrapFiniteSections.axes_continuous h h3 0 n).fst).abs

private theorem alternative {T:ℝ} (h3:3≤q) (hT:T∈Icc (0:ℝ) 1)
    (bound:∀n≤N,|unstable q L n (tags h 0) T|≤C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2)):
    Face C h T ∨ ∀ᶠt in 𝓝[Icc (0:ℝ) 1] T,∀n≤N,
      |unstable q L n (tags h 0) t|<C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2):=by
  classical
  by_cases face:Face C h T
  · exact Or.inl face
  refine Or.inr ?_
  have each (n:Fin (N+1)):∀ᶠt in 𝓝[Icc (0:ℝ) 1] T,
      |unstable q L n (tags h 0) t|<C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2):=by
    have hn:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
    have strict:|unstable q L n (tags h 0) T|<C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2):=
      lt_of_le_of_ne (bound n hn) (fun he=>face ⟨n,hn,he⟩)
    exact ((continuous_quiet h h3 n) T hT).eventually_lt continuousWithinAt_const strict
  filter_upwards [eventually_all.mpr each] with t ht
  exact fun n hn=>ht ⟨n,by omega⟩

/-- Includes time ZERO. No positive interval is asserted for a quiet
parameter already lying on the actual shooting face. -/
theorem on_regime {T:ℝ} (reg:Regime C B r h T):
    Face C h T ∨ ∀ᶠt in 𝓝[Icc (0:ℝ) 1] T,∀n≤N,
      |unstable q L n (tags h 0) t|<C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2):=by
  have geo:=reg.2.2.choose_spec.2.1
  exact alternative reg.1 geo.1 (fun n hn=>
    ((geo.2.2 0 n hn T ⟨geo.1.1,le_rfl⟩).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl)

/-- The actual quiet monitor passes from strictly earlier regimes to
the contact. It yields the precise permitted face or a strict common
neighborhood, with NO Regime or phase choice at the contact assumed. -/
theorem from_prefixes {T:ℝ} (h3:3≤q) (hT:T∈Ioc (0:ℝ) 1)
    (before:∀t∈Ico (0:ℝ) T,Regime C B r h t):
    Face C h T ∨ ∀ᶠt in 𝓝[Icc (0:ℝ) 1] T,∀n≤N,
      |unstable q L n (tags h 0) t|<C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2):=by
  have cl:T∈closure (Ico (0:ℝ) T):=by rw [closure_Ico hT.1.ne];exact ⟨hT.1.le,le_rfl⟩
  have sub:Ico (0:ℝ) T⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hT.2⟩
  apply alternative h3 ⟨hT.1.le,hT.2⟩
  intro n hn
  apply ContinuousWithinAt.closure_le cl (((continuous_quiet h h3 n) T ⟨hT.1.le,hT.2⟩).mono sub) continuousWithinAt_const
  intro t ht
  have geo:=(before t ht).2.2.choose_spec.2.1
  exact ((geo.2.2 0 n hn t ⟨ht.1,le_rfl⟩).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl

end EulerLean.Patch.BootstrapQuietFaceAlternative
