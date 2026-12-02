import EulerLean.Euler.CanonicalJointTimeCompactness
import EulerLean.Foundation.LocalLpRestriction

/-!
# Actual compatibility of the common local Euler velocity limits

Source PDF65, the actual localL2 limit after the common diagonal extraction.
The genuine contractive restriction map between the TWO distinct ball measures
sends the SAME original field sequence to its smaller-ball classes. Continuity
and uniqueness of limits force compatibility at EVERY physical time. The final
theorem constructs one common branch/radius subsequence with this compatibility
in its conclusion. No compatibility, limit identity, pressure or PDE certificate
is supplied as an input. A common representative and Euler identification
remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalCompatibleTimeLimit
open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTransport
open CanonicalLocalTimeCompactness
open scoped ENNReal Topology BoundedContinuousFunction

theorem constructed_limits_compatible {R r s : ℝ} (hrs : r≤s) (hr : 0<r) (hs : 0<s)
    (w₀ : ℕ → Plane → ℝ) (h1 : ∀ n, MemLp (w₀ n) 1 volume)
    (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hsp : ∀ n a, a∉Metric.closedBall (0:Plane) R → w₀ n a=0)
    (X : ℕ → ℕ → ℝ → C(Labels R,Plane))
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k)) (t : Time)
    {F : Lp Plane 2 (volume.restrict (Metric.ball (0:Plane) s))}
    {G : Lp Plane 2 (volume.restrict (Metric.ball (0:Plane) r))}
    (hF : Tendsto (fun n => fieldClass (h1 n) (hTop n) (hsp n) (hX n) s hs t) atTop (𝓝 F))
    (hG : Tendsto (fun n => fieldClass (h1 n) (hTop n) (hsp n) (hX n) r hr t) atTop (𝓝 G)) :
    LocalLpRestriction.ball hrs F=G := by
  let f : ℕ → Plane → Plane := fun n => BoundedEulerFlow.field (w₀ n) R (X n) t
  have hf (n : ℕ) : MemLp (f n) 2 (volume.restrict (Metric.ball (0:Plane) s)) :=
    (strongLocalL2Path_field (h1 n) (hTop n) (hsp n) (hX n) s hs).memLp t t.2
  exact LocalLpRestriction.ball_limits_compatible hrs hf hF hG

theorem exists_compatible_common_subsequence {B : Type*} [Countable B] {q M R : ℝ} (hq : 3≤q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a∉Metric.closedBall (0:Plane) R → w₀ b n a=0)
    (X : B → ℕ → ℕ → ℝ → C(Labels R,Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal+
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal≤M) :
    ∃ z : ∀ (b : B) (k : ℕ), Time →ᵇ Lp Plane 2
        (volume.restrict (Metric.ball (0:Plane) ((k:ℝ)+1))),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ (b : B) (k : ℕ),
          (∀ s t, dist (z b k s) (z b k t)≤
            CanonicalLocalTimeModulus.modulusConstant q M R ((k:ℝ)+1)*Real.sqrt (dist s t)) ∧
          TendstoUniformly (fun n t => fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n))
            (hX b (φ n)) ((k:ℝ)+1) (by positivity) t) (z b k) atTop) ∧
        ∀ (b : B) (k l : ℕ) (hkl : k≤l) (t : Time),
          LocalLpRestriction.ball (add_le_add (Nat.cast_le.mpr hkl) (le_refl (1:ℝ))) (z b l t)=z b k t := by
  obtain ⟨z,φ,hφ,hu⟩ := CanonicalJointTimeCompactness.exists_common_subsequence hq w₀ h1 hTop hs X hX hM
  refine ⟨z,φ,hφ,hu,?_⟩
  intro b k l hkl t
  exact constructed_limits_compatible (add_le_add (Nat.cast_le.mpr hkl) (le_refl (1:ℝ))) (by positivity) (by positivity)
    (fun n => w₀ b (φ n)) (fun n => h1 b (φ n)) (fun n => hTop b (φ n))
    (fun n => hs b (φ n)) (fun n => X b (φ n)) (fun n => hX b (φ n)) t
    ((hu b l).2.tendsto_at t) ((hu b k).2.tendsto_at t)

end EulerLean.Euler.CanonicalCompatibleTimeLimit
