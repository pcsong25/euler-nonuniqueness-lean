import EulerLean.Patch.BootstrapSectionTimes
import EulerLean.Patch.OriginalFiniteFamilyPartition
import EulerLean.Patch.OriginalFiniteDiskNorms
import EulerLean.Patch.TransportedDiskSupport
import EulerLean.Euler.BoundedEulerCanonicalWindow

/-!
# The actual finite disk histories used in the common bootstrap regime

Two finite bounded solutions determine all tagged densities by pulling
their signed initial disks back along their own inverse maps. The
paper's centroid, reference path and patch quantities refer to these same
histories. The original finite shooting construction supplies an instance
without changing the stored flow or the selected rotation.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFinitePair
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic BootstrapSectionTimes
open OriginalAmplificationState OriginalFiniteFamilyData
open scoped ENNReal

structure Pair (q L : ℝ) (N : ℕ) (hq : 1 < q) where
  initialCenters : Fin 2 → ℕ → Fin 4 → Plane
  evolution : ∀ mode, LagrangianEulerEvolution q hq (SignedHierarchyData.finiteDatum q L (N+1) (initialCenters mode))

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

def tags (h : Pair q L N hq) : Tags := fun mode n i t x =>
  TranslatedDiskLp.density (a q L n) (h.initialCenters mode n i) ((h.evolution mode).inverseFlow t x)

def reference (h : Pair q L N hq) (mode : Fin 2) : ℝ → Plane :=
  TransportedCanonicalReference.reference 1 (h.evolution mode).vorticity

def centers (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (t : ℝ) : Configuration :=
  fun i => center (tags h mode n i t)

def centered (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (t : ℝ) : Configuration :=
  let b := centers h mode n t
  fun i => (d q L n)⁻¹ • (b i - centroid (b 0) (b 1) (b 2) (b 3))

/-- The finite initial configuration in Section 6.2. The same quiet
parameters and one original top rotation determine all the disks. -/
def Prepared (h : Pair q L N hq) (B : ℝ) (v : VortexState) (ψ : ℝ) : Prop :=
  ∃ p : QuietHierarchyEulerParameterFamily.Parameters q L B N,
    ∀ (j : Fin (N+1)) (i : Fin 4),
      h.initialCenters 0 j i = QuietHierarchyEulerParameterFamily.centers q L B p (j,i) ∧
      h.initialCenters 1 j i = TriggeredHierarchyInitialData.centers q L B p v ψ (j,i)

theorem prepared_lower_centers {h : Pair q L N hq} {B ψ : ℝ} {v : VortexState}
    (hp : Prepared h B v ψ) {n : ℕ} (hn : n < N) (i : Fin 4) :
    h.initialCenters 1 n i = h.initialCenters 0 n i := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨hQ, hT⟩ := hp ⟨n, by omega⟩ i
  simpa [TriggeredHierarchyInitialData.centers, hn.ne, ← hQ] using hT

theorem tag_transport (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) :
    Flow.ExactTransport (tags h mode n i)
      (TranslatedDiskLp.density (a q L n) (h.initialCenters mode n i)) (h.evolution mode).flow := by
  apply (Flow.exactTransport_iff_eulerian (h.evolution mode).regularLagrangianFlow.inverse_at).mpr
  exact fun _ _ => Filter.EventuallyEq.rfl

theorem partition (h : Pair q L N hq) (mode : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (h.evolution mode).vorticity t =ᵐ[volume] fun x =>
      ∑ k ∈ Finset.range (N+1), ∑ i : Fin 4, ConfigurationField.strength i * (Gamma q L k * tags h mode k i t x) := by
  let e := h.evolution mode
  have hw := ((e.regularLagrangianFlow.inverse_at t ht).transport_iff _ _).mp (e.exactTransport t ht)
  filter_upwards [hw] with x hx
  exact hx.trans (SignedHierarchyData.finiteDatum_eq_sum _ _ _ _ _)

theorem disk_image (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2) (n : ℕ) (i : Fin 4)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SourceEssentialSupport.essentialSupport (tags h mode n i t) =
      CanonicalRegularFlow.forward (h.evolution mode).vorticity t ''
        Metric.closedBall (h.initialCenters mode n i) (a q L n) :=
  TransportedDiskSupport.canonical_tag_support h3 (h.evolution mode)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (a_pos q L n) _ (tag_transport h mode n i) t ht

def branch (mode : Fin 2) : Compactness.Branch := if mode = 0 then .quiet else .trig

theorem branch_mode (mode : Fin 2) : branchMode (branch mode) = mode := by
  fin_cases mode <;> decide

def original {s : Settings} {hq₀ : 1 < s.q} (f : FiniteFamily s N hq₀) (ψ : ℝ) :
    Pair s.q s.L N hq₀ where
  initialCenters mode := paddedCenters f ψ (branch mode)
  evolution mode := BoundedEulerCanonicalWindow.withDatum (OriginalFiniteFamilyData.evolution f ψ (branch mode))
    (datum_eq_finiteDatum f ψ (branch mode))

theorem original_prepared {s : Settings} {hq₀ : 1 < s.q} (f : FiniteFamily s N hq₀) (ψ : ℝ) :
    Prepared (original f ψ) s.B (s.u 0) ψ := by
  refine ⟨f.p, fun j i => ?_⟩
  have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
  simp [original, paddedCenters, branch, hj]

theorem original_tags {s : Settings} {hq₀ : 1 < s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (mode : Fin 2) {n : ℕ} (hn : n ≤ N) (i : Fin 4) :
    tags (original f ψ) mode n i = f.tags ψ mode n i := by
  funext t x
  have he := OriginalFiniteFamilyPartition.tag_eq_pullback f ψ (branch mode) n hn i t x
  rw [branch_mode] at he
  exact he.symm

end EulerLean.Patch.BootstrapFinitePair
