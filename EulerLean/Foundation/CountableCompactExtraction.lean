import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact

/-!
# One subsequence for countably many compact coordinates

Source PDF65 takes a diagonal subsequence over observation balls and BOTH
branches. Genuine compact product sets and primary sequential compactness
on the countable product give one strict subsequence before ALL coordinate
convergence assertions. Heterogeneous codomains allow different L2 measures
on different balls. Applying this general topological lemma to actual Euler
paths requires the proved compact sets and remains a separate step.
-/

noncomputable section
namespace EulerLean.CountableCompactExtraction
open Set Filter
open scoped Topology

theorem exists_common_subsequence {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, FirstCountableTopology (E i)]
    {K : ∀ i, Set (E i)} (hK : ∀ i, IsCompact (K i))
    (f : ℕ → ∀ i, E i) (hf : ∀ n i, f n i∈K i) :
    ∃ z : ∀ i, E i, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i, z i∈K i) ∧ (∀ i, Tendsto (fun n => f (φ n) i) atTop (𝓝 (z i))) := by
  have hc : IsCompact (Set.pi univ K) := isCompact_univ_pi hK
  obtain ⟨z,hz,φ,hφ,hu⟩ := hc.tendsto_subseq (fun n i _ => hf n i)
  refine ⟨z,φ,hφ,fun i => hz i (mem_univ i),?_⟩
  intro i
  exact ((continuous_apply i).tendsto z).comp hu

end EulerLean.CountableCompactExtraction
