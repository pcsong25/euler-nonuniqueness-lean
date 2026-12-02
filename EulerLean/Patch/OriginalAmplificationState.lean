import EulerLean.Patch.OriginalInitialSectionHistory
import EulerLean.Patch.OriginalPhysicalPhaseRestriction

/-! Finite shooting data use one original rotation parameter. Each
completed receiver retains its real measured donor times, true material
histories, signed first section and the full admissible phase interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationState
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval CorrectedEnergyStatic
open OriginalDonorHistoryWindow OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open MaterialGeometricFirstExit MaterialCombinedGeometricStop MaterialReceiverSectionPhase
open OriginalReceiverStoppedCharts OriginalFirstReceiverCrossing OriginalSectionTimeContinuity
open OriginalMaterialDonorQuery OriginalPhysicalPhaseRestriction StoppedWeightedReceiverCrossing
open SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

/-- The scalar choices and two matched orbits shared by all cutoffs. -/
structure Settings where
  q : ℝ
  L : ℝ
  B : ℝ
  δ : ℝ
  rn : ℝ
  ap : ℝ
  c : ℝ
  C : ℝ
  Cfr : ℝ
  hStar : ℝ
  sEnt : ℝ
  K : ℝ
  Λ : ℝ
  bound : ℝ
  rateBound : ℝ
  target : ℝ
  P : Arc
  u : ℝ→VortexState
  ent : Fin 2→ℝ
  tol : Fin 2→ℝ
  Cz : Fin 2→ℝ
  Mr : Fin 2→ℝ
  A : Fin 2→ℝ

def Settings.Cs (s : Settings) : ℝ := OriginalReceiverSectionSchedule.coefficient lambda cw s.hStar s.P.Tplus s.ent
def kind (N n : ℕ) : Fin 2 := if n+1=N then 0 else 1
def Settings.deadline (s : Settings) (N n : ℕ) : ℝ :=
  schedule lambda (s.ent (kind N n)) cw s.hStar*(1+ell s.q s.L n)

/-- The original solutions and the single reference vector for a given finite cutoff. -/
structure FiniteFamily (s : Settings) (N : ℕ) (hq₀ : 1<s.q) where
  quiet : ∀ p : Parameters s.q s.L s.B N,LagrangianEulerEvolution s.q hq₀ (QuietHierarchyEulerParameterFamily.initial s.q s.L s.B p)
  p : Parameters s.q s.L s.B N
  triggered : ∀ ψ : ℝ,LagrangianEulerEvolution s.q hq₀ (TriggeredHierarchyInitialData.initial s.q s.L s.B p (s.u 0) ψ)

variable {s : Settings} {N : ℕ} {hq₀ : 1<s.q}

def FiniteFamily.vorticities (f : FiniteFamily s N hq₀) (ψ : ℝ) (b : Fin 2) : ℝ→Plane→ℝ :=
  if b=0 then (f.quiet f.p).vorticity else (f.triggered ψ).vorticity

def FiniteFamily.tags (f : FiniteFamily s N hq₀) (ψ : ℝ) (b : Fin 2) : ℕ→Fin 4→ℝ→Plane→ℝ :=
  if b=0 then QuietHierarchyInitialCarrier.tag f.quiet f.p else TriggeredHierarchyFiniteTagDataC1.tag f.p (s.u 0) f.triggered ψ

def FiniteFamily.initialTags (f : FiniteFamily s N hq₀) (ψ : ℝ) : ℕ→Fin 4→Plane→ℝ :=
  TriggeredHierarchyFiniteTagDataC1.initialTag s.q s.L s.B f.p (s.u 0) ψ

/-- The donor rotation in the current section is an absolute real lift. -/
structure Frame where
  left : ℝ
  right : ℝ
  turn : ℤ
  phase : ℝ→ℝ
  direction : ℝ→ℝ
  quietPhase : ℝ→ℝ
  donors : ℝ→ℕ→Donor

def histories (f : FiniteFamily s N hq₀) (n : ℕ) (ψ : ℝ) (v : ℕ→Donor) : Prop :=
  ∀ m,n≤m → m+1≤N → History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N m (v m) (f.vorticities ψ 1)
    (f.tags ψ 1) (f.initialTags ψ) s.u ∧ exitTime s.q s.L m (v m)≤exitTime s.q s.L n (v n)

/-- Insert the newly measured donor and keep the actual earlier sections. -/
theorem insert_history (f : FiniteFamily s N hq₀) (n : ℕ) (ψ : ℝ) (v : ℕ→Donor) (w : Donor)
    (hOld : histories f (n+1) ψ v)
    (hNew : History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N n w (f.vorticities ψ 1) (f.tags ψ 1) (f.initialTags ψ) s.u)
    (hTime : exitTime s.q s.L (n+1) (v (n+1))≤exitTime s.q s.L n w) :
    histories f n ψ (Function.update v n w) := by
  intro m hnm hm
  by_cases h : m=n
  · subst m
    simpa only [Function.update_self] using And.intro hNew (le_refl (exitTime s.q s.L n w))
  · obtain ⟨hRow,hBefore⟩ := hOld m (by omega) hm
    simpa only [Function.update_self,Function.update_of_ne h] using And.intro hRow (hBefore.trans hTime)

def State (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ) (n : ℕ) (J : Frame) : Prop :=
  let i := kind N n
  let V := s.deadline N n
  let te := fun x=>exitTime s.q s.L n (J.donors x n)
  let μ := fun x=>f.tags (shoot x)
  let Ω := fun x=>f.vorticities (shoot x)
  let μ₀ := fun x=>f.initialTags (shoot x)
  psiMinus≤J.left ∧ J.right≤psiPlus ∧ Window J.left J.right J.turn J.phase ∧
  QuietLift s.q s.L n (QuietHierarchyInitialCarrier.tag f.quiet f.p) J.quietPhase ∧
  ((∀ x∈Icc J.left J.right,te x=0) ∨ ∃ A : ℝ,∀ x∈Icc J.left J.right,Direction s.q s.L A n J.phase te x) ∧
  ∀ x∈Icc J.left J.right,
    let w := J.donors x n
    J.phase x=relative (μ x 1) n (te x) (J.direction x) J.quietPhase ∧
    w.rotation=Circle.exp (J.direction x) ∧ 0≤w.ζ ∧ w.ζ≤s.target ∧
    histories f n (shoot x) (J.donors x) ∧ 0≤te x ∧ te x≤s.Cs*OriginalSectionSchedule.duration s.q s.L (n+1) N ∧
    (∀ t∈Icc (0:ℝ) (te x),|physicalDifference s.q s.L n (μ x) t|≤s.hStar/2) ∧
    Section s.q s.L s.δ s.rn s.c s.C s.Cfr s.sEnt s.Λ (te x) (s.ent i) V (J.direction x) w.ζ
      (s.tol i) (s.Cz i) (s.Mr i) (s.A i) (2*s.A i) s.hStar s.bound s.rateBound N n (Ω x) (μ x) (μ₀ x) s.u J.quietPhase ∧
    Past s.q s.L s.δ s.rn s.ap s.C s.hStar (te x) (s.ent i) V s.P.Tplus s.Cs N n (Ω x) (μ x) (μ₀ x)

/-- At level zero the first positive crossing already separates the two original solutions. -/
theorem terminal (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ) (J : Frame) (hS : State f shoot 0 J)
    (hArc : 0≤s.P.Tplus) (hSch : s.Cs*OriginalSectionSchedule.duration s.q s.L 0 N<1/4) :
    ∃ x∈Icc psiMinus psiPlus,∃ t∈Ioo (0:ℝ) (1/4),
      t=firstTime (physicalDifference s.q s.L 0 (f.tags (shoot x))) s.hStar ∧
      physicalDifference s.q s.L 0 (f.tags (shoot x)) t=s.hStar ∧
      (∀ z∈Ico (0:ℝ) t,|physicalDifference s.q s.L 0 (f.tags (shoot x)) z|<s.hStar) ∧
      region s.q s.L s.δ s.rn s.C 0 (f.vorticities (shoot x) 1) (f.tags (shoot x) 1)
        (f.initialTags (shoot x)) Strict t := by
  obtain ⟨hLeft,hRight,hWin,_,_,hAt⟩ := hS
  have hJ := hAt J.left (left_mem_Icc.mpr hWin.1.le)
  obtain ⟨_,_,_,_,_,_,_,_,_,hPast⟩ := hJ
  obtain ⟨_,_,hT,hSchedule,hD,hBefore,_,hStrict,_⟩ := hPast
  refine ⟨J.left,⟨hLeft,hWin.1.le.trans hRight⟩,_,⟨hT.1,?_⟩,rfl,hD,hBefore,hStrict⟩
  exact (le_add_of_nonneg_right (mul_nonneg (tau_pos s.q s.L 0).le hArc)).trans_lt (hSchedule.trans_lt hSch)

end EulerLean.Patch.OriginalAmplificationState
