import EulerLean.Euler.FiniteDiskEulerContinuity
import Mathlib.Topology.Sequences

/-!
# Literal continuity of center-indexed finite Euler paths and observables

Source PDF67–68, Corollary6.6. The primary compact-time continuous map
space realizes each genuine StrongLpPath. Certified uniform strong
convergence is exactly convergence in that actual function-space topology.
The primary sequential-space criterion then yields literal Continuous,
not an additional continuity assumption or a subsequence statement.

For ANY chosen family of actual Euler evolutions on a sequential parameter
space with a genuine continuous finite center map, fixed positive disk
radii and fixed real signed strengths are the only physical data. No
extension of that solution family outside its parameter space is required. The proved finite-disk Euler theorem discharges
all norm/carrier/initial-limit inputs for EVERY convergent center sequence.
The SAME chosen solutions therefore give continuous C_tL1 and C_tLq
vorticity paths and C_tL-infinity velocity paths. No current norm,
solution-map regularity, or parameter-dependent extraction is supplied.

The actual original-inverse disk tags give genuine continuous observable
paths with an explicitly complete Bochner target. Their primary compact
function-space limit, with all weighted integrability proved upstream,
gives literal center-parameter continuity for EVERY fixed continuous
observable. In particular this covers the tagged centroid and all real
or complex polynomial moments. These statements also restrict to any
compact disjoint-center parameter set. Root-selection neighborhood APIs
and endpoint crossing persistence are not asserted here; the certified
interior crossing theorem remains a separate explicit output.
-/

noncomputable section
namespace EulerLean.Euler.FiniteDiskParameterContinuity
open Set Filter MeasureTheory Compactness
open scoped Topology ENNReal
local notation "Time" => Icc (0 : ℝ) 1

/-- The genuine primary continuous-function-space realization of a strong Lp path. -/
def pathClass {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hp : 1 ≤ p} {f : ℝ → Plane → E} (h : StrongLpPath f p hp volume) :
    C(Time,Lp E p (volume : Measure Plane)) :=
  ⟨fun t ↦ (h.memLp t t.2).toLp (f t),h.continuous⟩

lemma path_tendsto {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hp : 1 ≤ p} {fn : ℕ → ℝ → Plane → E} {f : ℝ → Plane → E}
    (h : UniformStrongLpConvergence fn f p hp volume) :
    Tendsto (fun n ↦ pathClass (h.sequence_path n)) atTop (𝓝 (pathClass h.limit_path)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr h.tendstoUniformly

lemma continuous_paths_of_sequences {Param E : Type*} [TopologicalSpace Param] [SequentialSpace Param]
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : 1 ≤ p}
    {f : Param → ℝ → Plane → E} (hpath : ∀ c, StrongLpPath (f c) p hp volume)
    (hseq : ∀ (c : Param) (cn : ℕ → Param), Tendsto cn atTop (𝓝 c) →
      UniformStrongLpConvergence (fun n ↦ f (cn n)) (f c) p hp volume) :
    Continuous (fun c ↦ pathClass (hpath c)) := by
  apply continuous_iff_seqContinuous.mpr
  intro cn c hc
  exact path_tendsto (hseq c cn hc)

theorem continuous_paths {Param J : Type*} [TopologicalSpace Param] [SequentialSpace Param]
    [Fintype J] (η Γ : J → ℝ) (hη : ∀ j, 0 < η j)
    {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q)
    (centers : Param → J → Plane) (hcenters : Continuous centers)
    (e : ∀ a : Param, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (centers a))) : by
    letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨one_le_ofReal_of_one_lt hq₁⟩
    letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
    exact Continuous (fun a ↦ pathClass (e a).vorticity_l1) ∧
      Continuous (fun a ↦ pathClass (e a).vorticity_lp) ∧
      Continuous (fun a ↦ pathClass (UniformCanonicalTopConvergence.strong_top
        (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hq)
        (e a).vorticity_l1 (e a).vorticity_lp (e a).canonical)) := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨one_le_ofReal_of_one_lt hq₁⟩
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have hseq (a : Param) (an : ℕ → Param) (ha : Tendsto an atTop (𝓝 a)) :=
    FiniteDiskEulerContinuity.canonical_tags η Γ hη hq ((hcenters.tendsto a).comp ha)
      (fun n ↦ e (an n)) (e a)
  exact ⟨continuous_paths_of_sequences (fun a ↦ (e a).vorticity_l1) (fun a an ha ↦ (hseq a an ha).strong_one),
    continuous_paths_of_sequences (fun a ↦ (e a).vorticity_lp) (fun a an ha ↦ (hseq a an ha).strong_q),
    continuous_paths_of_sequences (fun a ↦ UniformCanonicalTopConvergence.strong_top
      (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hq)
      (e a).vorticity_l1 (e a).vorticity_lp (e a).canonical)
      (fun a an ha ↦ (hseq a an ha).velocity_top)⟩

def momentPath {Param J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (η Γ : J → ℝ) {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q)
    (centers : Param → J → Plane)
    (e : ∀ a : Param, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (centers a)))
    (j : J) {φ : Plane → E} (hφ : Continuous φ) (a : Param) : C(Time,E) :=
  ⟨fun t ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a) (η j) (centers a j) t x • φ x,
    FiniteDiskEulerContinuity.continuous_tag_moment hq (e a)
      (Patch.TranslatedDiskLp.memLp_finiteDensity Finset.univ η Γ (centers a) 1)
      (Patch.TranslatedDiskLp.memLp_finiteDensity Finset.univ η Γ (centers a) ⊤)
      (FiniteDiskEulerContinuity.tag_transport (e a) (η j) (centers a j)) hφ⟩

theorem continuous_moments {Param J E : Type*} [TopologicalSpace Param] [SequentialSpace Param]
    [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (η Γ : J → ℝ) (hη : ∀ j, 0 < η j) {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q)
    (centers : Param → J → Plane) (hcenters : Continuous centers)
    (e : ∀ a : Param, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (centers a)))
    (j : J) {φ : Plane → E} (hφ : Continuous φ) :
    Continuous (momentPath η Γ hq centers e j hφ) := by
  apply continuous_iff_seqContinuous.mpr
  intro an a ha
  have hc := (hcenters.tendsto a).comp ha
  obtain ⟨h1,hqData,hTop,hνTop,hCS,R,M,L,_,_,_,hs,hM,hL⟩ :=
    Patch.FiniteDiskDataContinuity.inputs η Γ hq₁ hc
  have hm := (TaggedMomentContinuity.actual_disk_moments hq (fun n ↦ e (an n)) hTop hs hM hL
    (e a) hνTop hCS h1 hqData ((continuous_apply j).tendsto (centers a) |>.comp hc) (hη j)
    (fun n ↦ FiniteDiskEulerContinuity.tag_transport (e (an n)) (η j) (centers (an n) j))
    (FiniteDiskEulerContinuity.tag_transport (e a) (η j) (centers a j)) hφ).2.2
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hm

end EulerLean.Euler.FiniteDiskParameterContinuity
