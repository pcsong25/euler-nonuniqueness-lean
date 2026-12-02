import EulerLean.Foundation.HalfHolderTimeCompactness

/-!
# Compact sets of actual paths with the source one-half modulus

Source PDF65 uses a common diagonal subsequence over both branches and all
observation balls. For each target compact set and radius-dependent modulus,
actual bounded continuous paths staying in that set and satisfying that
modulus form a CLOSED COMPACT set. Closedness follows from actual continuous
evaluations and closed inequalities; primary Arzela--Ascoli supplies compactness.
This gives genuine compact coordinates for one countable product extraction,
without separately choosing incompatible subsequences for each ball.
-/

noncomputable section
namespace EulerLean.HalfHolderPathCompactSet
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
variable {T E : Type*} [PseudoMetricSpace T] [CompactSpace T] [MetricSpace E]

def family (K : Set E) (C : ℝ) : Set (T →ᵇ E) :=
  {f | (∀ t, f t∈K) ∧ ∀ s t, dist (f s) (f t)≤C*Real.sqrt (dist s t)}

omit [CompactSpace T] in
theorem isClosed_family {K : Set E} (hK : IsClosed K) (C : ℝ) :
    IsClosed (family (T:=T) K C) := by
  have he : family (T:=T) K C=
      (⋂ t, (fun f : T →ᵇ E => f t) ⁻¹' K) ∩
        (⋂ s, ⋂ t, {f : T →ᵇ E | dist (f s) (f t)≤C*Real.sqrt (dist s t)}) := by
    ext f
    simp only [family,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage]
  rw [he]
  exact (isClosed_iInter (fun t => hK.preimage (BoundedContinuousFunction.lipschitz_eval_const t).continuous)).inter
    (isClosed_iInter (fun s => isClosed_iInter (fun t => isClosed_le
      ((BoundedContinuousFunction.lipschitz_eval_const s).continuous.dist
        (BoundedContinuousFunction.lipschitz_eval_const t).continuous) continuous_const)))

theorem isCompact_family {K : Set E} (hK : IsCompact K) (C : ℝ) :
    IsCompact (family (T:=T) K C) := by
  apply BoundedContinuousFunction.arzela_ascoli₂ K hK _ (isClosed_family hK.isClosed C)
  · intro f t hf
    exact hf.1 t
  · apply HalfHolderTimeCompactness.equicontinuous
    intro f s t
    exact f.2.2 s t

end EulerLean.HalfHolderPathCompactSet
