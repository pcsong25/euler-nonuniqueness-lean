import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A genuine bounded Hilbert-space weak subsequence

Source PDF65, weak compactness in the canonical Euler passage. Primary
sequential Banach--Alaoglu for the actual dual ball, followed by the genuine
Frechet--Riesz isometry, gives one strict subsequence and a bounded actual
Hilbert-space vector. Every fixed inner-product pairing converges. No weak
limit, reflexivity certificate or subsequence conclusion is assumed.

Only primary mathlib is imported. A read-only search inspected the private
WeakCompactness module, but no private proof or reflexivity graph is copied.
Applying this general lemma to genuine spacetime L2 vorticity/pressure
classes, recovering all required Lq bounds and identifying Euler remain
separate obligations. No global velocity L2 conclusion is asserted.
-/

noncomputable section
namespace EulerLean.HilbertWeakSequence
open Set Filter Metric
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

theorem exists_subsequence {x : ℕ → H} {C : ℝ} (hC : ∀ n, ‖x n‖≤C) :
    ∃ z : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ‖z‖≤C ∧
      ∀ y : H, Tendsto (fun n => inner ℝ (x (φ n)) y) atTop (𝓝 (inner ℝ z y)) := by
  let u : ℕ → WeakDual ℝ H := fun n => (InnerProductSpace.toDual ℝ H (x n)).toWeakDual
  have hu (n : ℕ) : u n∈WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C := by
    rw [mem_preimage,mem_closedBall_zero_iff]
    simpa only [u,StrongDual.toStrongDual_toWeakDual,LinearIsometryEquiv.norm_map] using hC n
  obtain ⟨F,hF,φ,hφ,ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) C) hu
  let z := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual F)
  refine ⟨z,φ,hφ,?_,?_⟩
  · have hb : ‖WeakDual.toStrongDual F‖≤C := by simpa only [mem_preimage,mem_closedBall,dist_zero_right] using hF
    simpa only [z,LinearIsometryEquiv.norm_map] using hb
  · intro y
    have hh := (WeakDual.eval_continuous y).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def,u,StrongDual.toWeakDual_apply,InnerProductSpace.toDual_apply_apply,
      z,InnerProductSpace.toDual_symm_apply,WeakDual.toStrongDual_apply] using hh

end EulerLean.HilbertWeakSequence
