import EulerLean.Patch.BootstrapRegimeGeometry
import EulerLean.Patch.WienerIntrinsicProfile

/-!
# Active comparison on the physical bootstrap interval

The norm at index `n` uses its actual adjacent donor's outgoing time.
All earlier graphs represent the transported physical disks, and each
real phase lift starts at the original axes. The larger strip controls
each graph and the smaller strip enters the maximum over coarser indices.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapRegimeComparison

open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic WeightedWienerSpace
open BootstrapSectionTimes BootstrapFinitePair HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedLowerCoordinateC1

structure Constants where
  cw : ℝ
  Cw : ℝ
  CE : ℝ
  Cθ : ℝ
  Cg : ℝ
  κ : ℝ
  Λ : ℝ
  sEnt : ℝ
  Csched : ℝ
  Cclock : ℝ

def Constants.admissible (B : Constants) : Prop :=
  0 < B.cw ∧ B.cw < B.Cw ∧ 0 < B.CE ∧ 0 < B.Cθ ∧ 0 < B.Cg ∧
    0 < B.κ ∧ B.κ ≤ 1/4 ∧ 0 < B.Λ ∧ 0 < B.sEnt ∧ 0 < B.Csched ∧ 0 < B.Cclock

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

def Active (C : BootstrapRegimeGeometry.Constants) (h : Pair q L N hq) (H : ℝ) (n : ℕ)
    (te t : ℝ) : Prop :=
  n < N ∧ outgoing q L N (n+1) H C.hStar C.Rout (tags h) = some te ∧ te ≤ t ∧
    inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t

abbrev Phases (n : ℕ) := Fin (n+1) → Fin 2 → ℝ → ℝ
abbrev Graphs (n : ℕ) := Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ

def PhaseData (h : Pair q L N hq) (n : ℕ) (Φ : Phases n) (t : ℝ) : Prop :=
  ∀ (j : Fin (n+1)) (mode : Fin 2), let γ := axes q L j (tags h mode)
    ContinuousOn (Φ j mode) (Icc 0 t) ∧
    Φ j mode 0 = Complex.arg (γ 0).1.1 - SourceCommonPhasePaths.relativePhase (γ 0).1/2 ∧
    ∀ u ∈ Icc (0 : ℝ) t, γ u = FullChartSmooth.inverseTuple (actualParameters q L (tags h mode) j (Φ j mode) u)

def GraphData (B : Constants) (h : Pair q L N hq) (n : ℕ) (G : Graphs n) (t : ℝ) : Prop :=
  ∀ (j : Fin n) (i : Fin 4) (mode : Fin 2),
    let s := t/tau q L j
    let η := eta q L j
    let g := G j i mode (s/η^2)
    let f := coefficients (CircularMultiplier.weight (B.κ/4) 1) g
    let ρ := B.κ-B.Λ*s
    let μ := tags h mode j i t
    WienerIntrinsicProfile.Represents (a q L j) μ (B.κ/4) (center μ) g ∧
    Summable (fun m : ℤ => CircularMultiplier.weight ρ 1 m * ‖f m‖) ∧
    CircularMultiplier.wienerNorm ρ 1 f ≤ 2*B.Cg*η^2

def rate (h : Pair q L N hq) (te : ℝ) (n : ℕ) (Φ : Phases n) (s : ℝ) : ℝ :=
  let p := fun mode => actualParameters q L (tags h mode) n (Φ (Fin.last n) mode)
    (SourceNormalizationJetsC1.time te (tau q L n) s)
  SourceSaddleRateDifference.effectiveRate (p 1).1 (p 0).1

def At (C : BootstrapRegimeGeometry.Constants) (B : Constants) (h : Pair q L N hq)
    (n : ℕ) (Φ : Phases n) (G : Graphs n) (te t : ℝ) : Prop :=
  let τ := tau q L n
  let s := (t-te)/τ
  let ε := epsilon q L n
  let η := eta q L n
  let a := rate h te n Φ
  let D := ReceiverFineWeightedIntegral.actualDifference q L te n (tags h) Φ
  let E := ReceiverMaterialSupremum.errors ε
    (ReceiverMaterialSupremum.components q L B.κ B.Λ te s n (tags h) Φ G a)
  PhaseData h n Φ t ∧ (∀ u ∈ Icc te t, GraphData B h n G u) ∧
    IntegrableOn a (Icc 0 s) ∧ ContinuousOn D (Icc 0 s) ∧
    ContinuousOn (fun v => coordinateMaximum q L B.κ B.Λ (tags h) n Φ G
      (SourceNormalizationJetsC1.time te τ v)) (Icc 0 s) ∧
    |(D s).1.2.1| ≤ C.hStar ∧ E.1 ≤ 2*B.Cw ∧ ‖(positionRatio q L n)⁻¹ • (D s).2.2‖ ≤ 1 ∧
    E.2.2 ≤ 2*B.CE*(ε+η^2)*(1+E.1) ∧ E.2.1 ≤ 2*B.Cθ*(ε+η^2)*(1+E.1) ∧
    (B.sEnt ≤ s → B.cw/2*ε ≤ CurrentWeightedDifferenceIntegral.weight a s*(D s).1.2.1) ∧
    s ≤ B.Csched*(1+ell q L n) ∧ te/τ ≤ B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n

/-- Whenever a donor has entered its pair stage, one choice of the true
material coordinates applies on every active prefix of this receiver. -/
def Comparison (C : BootstrapRegimeGeometry.Constants) (B : Constants) (h : Pair q L N hq) (H : ℝ) : Prop :=
  B.admissible ∧ ∀ n < N, ∃ (Φ : Phases n) (G : Graphs n),
    ∀ te t, t ∈ Icc (0 : ℝ) H → Active C h H n te t → At C B h n Φ G te t

theorem top_inactive (C : BootstrapRegimeGeometry.Constants) (h : Pair q L N hq) (H te t : ℝ) :
    ¬Active C h H N te t := fun hx => (Nat.lt_irrefl N) hx.1

theorem graph_coefficients {B : Constants} {h : Pair q L N hq} {n : ℕ} {G : Graphs n} {t : ℝ}
    (hG : GraphData B h n G t) (j : Fin n) (i : Fin 4) (mode : Fin 2) :
    WienerIntrinsicProfile.modes (a q L j) (tags h mode j i t) =
      coefficients (CircularMultiplier.weight (B.κ/4) 1)
        (G j i mode ((t/tau q L j)/(eta q L j)^2)) :=
  WienerIntrinsicProfile.modes_eq (a_pos q L j) (hG j i mode).1

end EulerLean.Patch.BootstrapRegimeComparison
