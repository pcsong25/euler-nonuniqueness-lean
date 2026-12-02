import EulerLean.Foundation.LocalLpRestriction
import EulerLean.Imported.LeanPDE.JointRepresentative

/-!
# One joint representative of compatible local L2 paths

Source PDF65, the representative step after common local-L2 extraction.
The already audited joint-representative theorem supplies an actual joint
representative for EACH ball and EVERY parameter. The smallest positive
integer ball containing a point is a genuine measurable countable choice.
It glues these representatives into ONE spatially global joint function.
Compatibility of the actual quotient classes and a countable intersection
of spatial conull sets prove agreement on EVERY ball at EVERY time.

The null sets may depend on time; no common spatial conull set for all
times, pointwise equality of class representatives, or new selection axiom
is assumed. Continuous local classes are preserved through both endpoints
of any compact time parameter. Actual class compatibility must be derived
from the same converging fields before this generic gluing lemma is used.
-/

noncomputable section
namespace EulerLean.LocalLpJointRepresentative

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def ballMeasure (k : ℕ) : Measure Plane := volume.restrict (ball (0 : Plane) ((k : ℝ) + 1))

theorem exists_ball (x : Plane) : ∃ k : ℕ, ‖x‖ < (k : ℝ) + 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact ⟨k, by linarith⟩

def ballIndex (x : Plane) : ℕ := Nat.find (exists_ball x)

/-- The joint gluing has every-parameter, every-ball section agreement. -/
theorem exists_joint_representative {A : Type*} [MeasurableSpace A]
    (z : ∀ k : ℕ, A → Lp Plane 2 (ballMeasure k))
    (hz : ∀ k, StronglyMeasurable (z k))
    (hcompat : ∀ (j k : ℕ) (hjk : j ≤ k) (t : A),
      LocalLpRestriction.ball (show (j : ℝ) + 1 ≤ (k : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hjk 1)
        (z k t) = z j t) :
    ∃ U : A × Plane → Plane, StronglyMeasurable U ∧
      ∀ k t, (fun x => U (t, x)) =ᵐ[ballMeasure k] (z k t : Plane → Plane) := by
  choose V hV hs using fun k => (hz k).exists_stronglyMeasurable_jointLpRepresentative
  let U : A × Plane → Plane := fun p => V (ballIndex p.2) p
  have hUm : StronglyMeasurable U := by
    have hm : Measurable U := Measurable.find (fun k => (hV k).measurable)
      (fun k => measurableSet_lt measurable_snd.norm measurable_const) (fun p => exists_ball p.2)
    exact hm.stronglyMeasurable
  refine ⟨U, hUm, ?_⟩
  intro k t
  have hgood : ∀ᵐ x ∂(volume : Measure Plane), ∀ j : ℕ, j ≤ k →
      x ∈ ball (0 : Plane) ((j : ℝ) + 1) → V j (t, x) = z k t x := by
    apply ae_all_iff.mpr
    intro j
    by_cases hjk : j ≤ k
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
      have hr : (LocalLpRestriction.ball hle (z k t) : Plane → Plane) =ᵐ[ballMeasure j] z k t :=
        LocalLpRestriction.coeFn_restrict (Measure.restrict_mono (ball_subset_ball hle) le_rfl) (z k t)
      rw [hcompat j k hjk t] at hr
      have heq := (hs j t).trans hr
      have hg : ∀ᵐ x ∂(volume : Measure Plane), x ∈ ball (0 : Plane) ((j : ℝ) + 1) →
          V j (t, x) = z k t x := (ae_restrict_iff' measurableSet_ball).mp heq
      exact hg.mono fun x hx _ => hx
    · exact Eventually.of_forall fun _ h => False.elim (hjk h)
  filter_upwards [hgood.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_ball] with x hx hxk
  have hj : x ∈ ball (0 : Plane) ((ballIndex x : ℝ) + 1) := by
    simpa only [mem_ball_zero_iff, ballIndex] using Nat.find_spec (exists_ball x)
  have hmin : ballIndex x ≤ k := Nat.find_min' (exists_ball x)
    (by simpa only [mem_ball_zero_iff] using hxk)
  exact hx (ballIndex x) hmin hj

/-- Continuous compatible class paths give one actual joint representative with
genuine local membership, exact class equality and continuous local classes. -/
theorem exists_joint_continuous_classes {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A]
    (z : ∀ k : ℕ, A → Lp Plane 2 (ballMeasure k)) (hz : ∀ k, Continuous (z k))
    (hcompat : ∀ (j k : ℕ) (hjk : j ≤ k) (t : A),
      LocalLpRestriction.ball (show (j : ℝ) + 1 ≤ (k : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hjk 1)
        (z k t) = z j t) :
    ∃ U : A × Plane → Plane, StronglyMeasurable U ∧
      ∃ hU : ∀ k t, MemLp (fun x => U (t, x)) 2 (ballMeasure k),
        (∀ k t, (hU k t).toLp (fun x => U (t, x)) = z k t) ∧
        (∀ k, Continuous (fun t => (hU k t).toLp (fun x => U (t, x)))) := by
  obtain ⟨U, hUm, hs⟩ := exists_joint_representative z (fun k => (hz k).stronglyMeasurable) hcompat
  have hU (k : ℕ) (t : A) : MemLp (fun x => U (t, x)) 2 (ballMeasure k) :=
    (Lp.memLp (z k t)).ae_eq (hs k t).symm
  have heq (k : ℕ) (t : A) : (hU k t).toLp (fun x => U (t, x)) = z k t := by
    apply Lp.ext
    exact (hU k t).coeFn_toLp.trans (hs k t)
  refine ⟨U, hUm, hU, heq, ?_⟩
  intro k
  simpa only [heq] using hz k

/-- The SAME joint function has genuine continuous L2 classes on EVERY
observation ball, through all times in the original parameter domain. -/
theorem exists_joint_continuous_all_local {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A]
    (z : ∀ k : ℕ, A → Lp Plane 2 (ballMeasure k)) (hz : ∀ k, Continuous (z k))
    (hcompat : ∀ (j k : ℕ) (hjk : j ≤ k) (t : A),
      LocalLpRestriction.ball (show (j : ℝ) + 1 ≤ (k : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hjk 1)
        (z k t) = z j t) :
    ∃ U : A × Plane → Plane, StronglyMeasurable U ∧
      ∃ hU : ∀ (r : ℝ) (t : A), MemLp (fun x => U (t, x)) 2 (volume.restrict (ball (0 : Plane) r)),
        (∀ r, Continuous (fun t => (hU r t).toLp (fun x => U (t, x)))) ∧
        (∀ (k : ℕ) (t : A), (hU ((k : ℝ) + 1) t).toLp (fun x => U (t, x)) = z k t) := by
  obtain ⟨U, hUm, hI, hIe, hIc⟩ := exists_joint_continuous_classes z hz hcompat
  have hU (r : ℝ) (t : A) : MemLp (fun x => U (t, x)) 2 (volume.restrict (ball (0 : Plane) r)) := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact (hI k t).mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ (k : ℝ) + 1)) le_rfl)
  refine ⟨U, hUm, hU, ?_, ?_⟩
  · intro r
    obtain ⟨k, hk⟩ := exists_nat_gt r
    have hle : r ≤ (k : ℝ) + 1 := by linarith
    have heq (t : A) : (hU r t).toLp (fun x => U (t, x)) =
        LocalLpRestriction.ball hle ((hI k t).toLp (fun x => U (t, x))) :=
      (LocalLpRestriction.restrict_toLp _ (hI k t)).symm
    have hfun : (fun t => (hU r t).toLp (fun x => U (t, x))) =
        (LocalLpRestriction.ball hle) ∘ (fun t => (hI k t).toLp (fun x => U (t, x))) :=
      funext heq
    rw [hfun]
    exact (LocalLpRestriction.ball hle).continuous.comp (hIc k)
  · exact hIe

end EulerLean.LocalLpJointRepresentative
