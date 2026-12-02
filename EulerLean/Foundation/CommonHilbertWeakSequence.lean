import EulerLean.Foundation.HilbertWeakSequence
import EulerLean.Foundation.CountableCompactExtraction

/-!
# One weak subsequence for countably many actual Hilbert coordinates

Source PDF65, simultaneous vorticity/pressure extraction after local velocity
compactness. Each genuine dual closed ball is compact by PRIMARY Banach–Alaoglu
and metrizable by primary separability. Their countable product is compact and
first countable. One strict subsequence converges in every actual weak-dual
coordinate; Frechet–Riesz constructs bounded original Hilbert-space vectors.
The subsequence is chosen BEFORE all coordinates and all inner-product tests.

No weak limits, reflexivity graph, subsequences or compatibility conclusions
are assumed. Applying this lemma requires genuine norm bounds in the actual
spacetime spaces. No global velocity L2 conclusion is involved.
-/

noncomputable section
namespace EulerLean.CommonHilbertWeakSequence
open Set Filter Metric
open scoped Topology
variable {ι : Type*} [Countable ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, TopologicalSpace.SeparableSpace (H i)]

theorem exists_common_subsequence {x : ℕ → ∀ i, H i} {C : ι → ℝ}
    (hC : ∀ n i, ‖x n i‖≤C i) :
    ∃ z : ∀ i, H i, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i, ‖z i‖≤C i) ∧
      ∀ i (y : H i), Tendsto (fun n => inner ℝ (x (φ n) i) y) atTop (𝓝 (inner ℝ (z i) y)) := by
  let K (i : ι) : Set (WeakDual ℝ (H i)) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (H i)) (C i)
  have hc (i : ι) : IsCompact (K i) := WeakDual.isCompact_closedBall 0 (C i)
  let (i : ι) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hc i)
  let (i : ι) : TopologicalSpace.MetrizableSpace (K i) :=
    WeakDual.metrizable_of_isCompact ℝ (H i) (K i) (hc i)
  let u (n : ℕ) (i : ι) : K i :=
    ⟨(InnerProductSpace.toDual ℝ (H i) (x n i)).toWeakDual,by
      simpa only [K,mem_preimage,mem_closedBall_zero_iff,
        StrongDual.toStrongDual_toWeakDual,LinearIsometryEquiv.norm_map] using hC n i⟩
  obtain ⟨F,_hF,φ,hφ,ht⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (∀ i, K i))).tendsto_subseq (x := u) (fun _ => mem_univ _)
  let z (i : ι) := (InnerProductSpace.toDual ℝ (H i)).symm (WeakDual.toStrongDual (F i).val)
  refine ⟨z,φ,hφ,?_,?_⟩
  · intro i
    have hb : ‖WeakDual.toStrongDual (F i).val‖≤C i := by
      simpa only [K,mem_preimage,mem_closedBall_zero_iff] using (F i).property
    simpa only [z,LinearIsometryEquiv.norm_map] using hb
  · intro i y
    have hi := ((continuous_subtype_val.comp (continuous_apply i)).tendsto F).comp ht
    have hh := (WeakDual.eval_continuous y).continuousAt.tendsto.comp hi
    simpa only [u,Function.comp_def,StrongDual.toWeakDual_apply,InnerProductSpace.toDual_apply_apply,
      z,InnerProductSpace.toDual_symm_apply,WeakDual.toStrongDual_apply] using hh

end EulerLean.CommonHilbertWeakSequence
