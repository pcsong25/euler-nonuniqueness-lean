import EulerLean.Euler.CanonicalCompatibleTimeLimit
import EulerLean.Foundation.LocalLpJointRepresentative

/-!
# ONE actual joint velocity representative and uniform convergence on EVERY ball

Source PDF65 (6.6), after the common branch/radius extraction. Actual limit
compatibility is proved from the SAME original fields. The audited joint
selection and countable gluing construct ONE jointly strongly measurable
velocity for each branch, with genuine continuous localL2 classes through
EVERY physical time. The same strict subsequence converges uniformly in time
on EVERY positive REAL observation radius, by the actual contractive
restriction from a larger integer ball. Neither compatibility, representative
selection, time continuity nor convergence is supplied as an input.

The inputs are actual finite Euler construction data with common L1/Lq and
support bounds. No common infinity bound or global velocityL2 is assumed.
Canonical weak Euler identification and rough Lagrangian flows of this limit
remain separate; the full source Lemma6.3/Proposition6.1 is not claimed.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalRepresentedTimeLimit
open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTransport
open CanonicalLocalTimeCompactness
open scoped ENNReal Topology BoundedContinuousFunction

theorem exists_common_representative {B : Type*} [Countable B] {q M R : ℝ} (hq : 3≤q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a∉Metric.closedBall (0:Plane) R → w₀ b n a=0)
    (X : B → ℕ → ℕ → ℝ → C(Labels R,Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal+
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal≤M) :
    ∃ U : B → Time×Plane → Plane, (∀ b, StronglyMeasurable (U b)) ∧
      ∃ hU : ∀ b (r : ℝ) (t : Time), MemLp (fun x => U b (t,x))
          2 (volume.restrict (Metric.ball (0:Plane) r)),
        (∀ b r, Continuous (fun t => (hU b r t).toLp (fun x => U b (t,x)))) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ b (r : ℝ) (hr : 0<r),
          TendstoUniformly (fun n t => fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n))
            (hX b (φ n)) r hr t) (fun t => (hU b r t).toLp (fun x => U b (t,x))) atTop := by
  obtain ⟨z,φ,hφ,hu,hcompat⟩ := CanonicalCompatibleTimeLimit.exists_compatible_common_subsequence
    hq w₀ h1 hTop hs X hX hM
  have hrepr (b : B) := LocalLpJointRepresentative.exists_joint_continuous_all_local
    (fun k t => z b k t) (fun k => (z b k).continuous) (fun j k hjk t => hcompat b j k hjk t)
  choose U hUm hU hUc hUe using hrepr
  refine ⟨U,hUm,hU,hUc,φ,hφ,?_⟩
  intro b r hr
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have hle : r≤(k:ℝ)+1 := by linarith
  let A := LocalLpRestriction.ball hle
  have hconv := A.uniformContinuous.comp_tendstoUniformly ((hu b k).2)
  have hseq (n : ℕ) (t : Time) : A
      (fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n)) (hX b (φ n))
        ((k:ℝ)+1) (by positivity) t)=
      fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n)) (hX b (φ n)) r hr t := by
    exact LocalLpRestriction.restrict_toLp _
      ((strongLocalL2Path_field (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n)) (hX b (φ n))
        ((k:ℝ)+1) (by positivity)).memLp t t.2)
  have hlim (t : Time) : A (z b k t)=(hU b r t).toLp (fun x => U b (t,x)) := by
    rw [← hUe b k t]
    exact LocalLpRestriction.restrict_toLp _ (hU b ((k:ℝ)+1) t)
  simpa only [Function.comp_def,hseq,hlim] using hconv

end EulerLean.Euler.CanonicalRepresentedTimeLimit
