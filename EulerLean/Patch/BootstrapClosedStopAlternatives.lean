import EulerLean.Patch.BootstrapFirstStopHorizon
import EulerLean.Patch.BootstrapInitialWholeRegime
import EulerLean.Patch.BootstrapOriginalRegimeAtContact

/-! Stopping and restarting the physical finite pair. A weak quiet history
may touch a face. The supremum uses all genuine prefixes, including those
on the other side of a prescribed crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapClosedStopAlternatives
open Set Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1 BootstrapOriginalRegimeAtContact

variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
  {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

def QuietAt (C:Constants) (h:Pair q L N hq) (t:ℝ):Prop:=
  ∀n≤N,|unstable q L n (tags h 0) t|≤C.BRef*ReferenceBox.width q L n

def Reopens (C:Constants) (B:BootstrapRegimeComparison.Constants) (r:Reference) (h:Pair q L N hq) (H:ℝ):Prop:=
  ∀U∈Ioc H (1:ℝ),(∀t∈Icc H U,QuietAt C h t) → ∃V∈Ioc H U,Regime C B r h V

def Boundary (C:Constants) (B:BootstrapRegimeComparison.Constants) (r:Reference) (h:Pair q L N hq) (H:ℝ):Prop:=
  H∈Icc (0:ℝ) 1 ∧ (∀t∈Ico (0:ℝ) H,Regime C B r h t) ∧ ∀t∈Ioc H (1:ℝ),¬Regime C B r h t

def Continuation (C:Constants) (B:BootstrapRegimeComparison.Constants) (r:Reference) (h:Pair q L N hq):Prop:=
  ∀H∈Icc (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → SignedContacts C B h H →
    Regime C B r h H ∧ Reopens C B r h H

theorem from_initial {ψ:ℝ} (reg:Regime C B r h 0)
    (seed:∀U∈Ioc (0:ℝ) 1,(∀t∈Icc (0:ℝ) U,QuietAt C h t) →
      ∃V∈Ioc (0:ℝ) U,BootstrapInitialWholeRegime.Prefix C B r h ψ V):
    Reopens C B r h 0:=by
  intro U hU quiet
  obtain ⟨V,hV,p⟩:=seed U hU quiet
  exact ⟨V,hV,BootstrapInitialWholeRegime.regime reg.1 reg.2.1 reg.2.2.choose_spec.2.2.1 p ⟨hV.1.le,le_rfl⟩⟩

theorem exists_boundary (initial:Regime C B r h 0):∃H,Boundary C B r h H:=
  BootstrapFirstStopHorizon.exists_boundary initial

theorem previous_le {H t:ℝ} (boundary:Boundary C B r h H) (reg:Regime C B r h t):t≤H:=by
  by_contra bad
  exact boundary.2.2 t ⟨lt_of_not_ge bad,reg.2.2.choose_spec.2.1.1.2⟩ reg

theorem end_of_quiet {H:ℝ} (boundary:Boundary C B r h H) (restart:Reopens C B r h H)
    (quiet:∀t∈Icc H (1:ℝ),QuietAt C h t):H=1:=by
  apply le_antisymm boundary.1.2
  by_contra bad
  obtain ⟨V,hV,reg⟩:=restart 1 ⟨lt_of_not_ge bad,le_rfl⟩ quiet
  exact boundary.2.2 V hV reg

/-- On an admitted active step the only terminal obstruction before time
one is the actual quiet face. A positive seed is unnecessary at zero. -/
theorem face_or_end {H:ℝ} (boundary:Boundary C B r h H) (continueAt:Continuation C B r h)
    (signed:SignedContacts C B h H):
    Regime C B r h H ∧ (H=1 ∨ BootstrapQuietFaceAlternative.Face C h H):=by
  obtain ⟨reg,restart⟩:=continueAt H boundary.1 boundary.2.1 signed
  refine ⟨reg,?_⟩
  rcases boundary.1.2.lt_or_eq with interior|endpt
  · rcases BootstrapQuietFaceAlternative.on_regime reg with face|strict
    · exact Or.inr face
    obtain ⟨U,hU,p⟩:=BootstrapStageNeighborhood.right_interval boundary.1.1 interior strict
    obtain ⟨V,hV,regV⟩:=restart U hU (fun t ht n hn=>(p t ht n hn).le)
    exact (boundary.2.2 V ⟨hV.1,hV.2.trans hU.2⟩ regV).elim
  · exact Or.inl endpt

theorem through_one (initial:Regime C B r h 0) (continueAt:Continuation C B r h)
    (signed:∀H∈Icc (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → SignedContacts C B h H)
    (quiet:∀t∈Icc (0:ℝ) 1,QuietAt C h t):Regime C B r h 1:=by
  obtain ⟨H,boundary⟩:=exists_boundary initial
  obtain ⟨reg,restart⟩:=continueAt H boundary.1 boundary.2.1 (signed H boundary.1 boundary.2.1)
  have endpt:=end_of_quiet boundary restart (fun t ht=>quiet t ⟨boundary.1.1.trans ht.1,ht.2⟩)
  exact endpt ▸ reg

end EulerLean.Patch.BootstrapClosedStopAlternatives
