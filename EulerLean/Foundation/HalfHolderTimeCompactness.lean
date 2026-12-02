import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Actual compact-time extraction with the source one-half modulus

Source PDF65, finite time mesh plus common spatial compactness after (6.7).
For a family whose actual values lie in a compact metric set, the genuine
common square-root distance estimate proves equicontinuity and continuity
of every path. Primary Arzela--Ascoli then yields one strict subsequence
converging uniformly in time. The actual limit stays in the same compact
set and retains the same distance modulus. No derivative, evolution or
compactness conclusion is supplied as a hypothesis. Applying this general
calculus leaf to actual canonical L2 classes remains a separate step.
-/

noncomputable section
namespace EulerLean.HalfHolderTimeCompactness
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
variable {T E : Type*} [PseudoMetricSpace T] [CompactSpace T] [MetricSpace E]

omit [CompactSpace T] in
theorem equicontinuous {ι : Type*} {f : ι → T → E} {C : ℝ}
    (hmod : ∀ i s t, dist (f i s) (f i t) ≤ C*Real.sqrt (dist s t)) : Equicontinuous f := by
  refine equicontinuous_of_continuity_modulus (fun r => C*Real.sqrt r) ?_ f ?_
  · simpa only [Real.sqrt_zero,mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.const_mul C :
        Tendsto (fun r : ℝ => C*Real.sqrt r) (𝓝 0) (𝓝 (C*Real.sqrt 0)))
  · exact fun s t i => hmod i s t

def path {f : T → E} (hc : Continuous f) : T →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact ⟨f,hc⟩

theorem exists_uniform_subsequence {f : ℕ → T → E} {C : ℝ} {K : Set E}
    (hK : IsCompact K) (hmem : ∀ n t, f n t∈K)
    (hmod : ∀ n s t, dist (f n s) (f n t) ≤ C*Real.sqrt (dist s t)) :
    ∃ z : T →ᵇ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ t, z t∈K) ∧ (∀ s t, dist (z s) (z t)≤C*Real.sqrt (dist s t)) ∧
      TendstoUniformly (fun n t => f (φ n) t) z atTop := by
  have he := equicontinuous hmod
  let F : ℕ → T →ᵇ E := fun n => path (he.continuous n)
  have hEqui : Equicontinuous ((↑) : range F → T → E) := by
    refine equicontinuous_of_continuity_modulus (fun r => C*Real.sqrt r) ?_ _ ?_
    · simpa only [Real.sqrt_zero,mul_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.const_mul C :
          Tendsto (fun r : ℝ => C*Real.sqrt r) (𝓝 0) (𝓝 (C*Real.sqrt 0)))
    · rintro s t ⟨g,n,rfl⟩
      exact hmod n s t
  have hc : IsCompact (closure (range F)) := BoundedContinuousFunction.arzela_ascoli K hK (range F)
    (by rintro g t ⟨n,rfl⟩;exact hmem n t) hEqui
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hu : TendstoUniformly (fun n t => f (φ n) t) z atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hz
  refine ⟨z,φ,hφ,?_,?_,hu⟩
  · intro t
    exact hK.isClosed.mem_of_tendsto (hu.tendsto_at t) (Eventually.of_forall fun n => hmem (φ n) t)
  · intro s t
    exact le_of_tendsto ((hu.tendsto_at s).dist (hu.tendsto_at t)) (Eventually.of_forall fun n => hmod (φ n) s t)

end EulerLean.HalfHolderTimeCompactness
