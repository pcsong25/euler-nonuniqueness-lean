import EulerLean.Foundation.LocalL1Completion
import EulerLean.Imported.LeanPDE.JointRepresentative

/-!
# One actual joint representative of compatible continuous local L1 paths

The audited generic joint-Lp representative theorem gives EVERY-parameter
spatial section agreement for each actual L1 class path. The already proved
smallest-ball index from LocalL1Completion glues these into ONE spatially
global strongly measurable function. Genuine restriction identities and a
countable spatial conull intersection prove agreement on every integer ball
at EVERY parameter. Restriction then gives continuous actual L1 classes on
EVERY real observation ball.

This reuses the public LocalLpJointRepresentative countable gluing mechanism
at exponent ONE; no private proof or selection oracle is introduced. The
time parameter is arbitrary with the stated Borel/countability hypotheses.
Null sets may depend on time. No common all-time pointwise section identity,
trajectory regularity, measure preservation or inverse property is claimed.
Actual class compatibility must be proved from the same approximating maps
before this generic construction is applied.
-/

noncomputable section
namespace EulerLean.LocalL1JointRepresentative
open Set Filter MeasureTheory Metric LocalL1Completion
open scoped ENNReal Topology

theorem ballMeasure_mono {j k : ℕ} (hjk : j ≤ k) : ballMeasure j ≤ ballMeasure k :=
  Measure.restrict_mono (ball_subset_ball (add_le_add (Nat.cast_le.mpr hjk) (le_refl (1 : ℝ)))) le_rfl

/-- ONE joint representative with EVERY-parameter section agreement on every
ball; compatibility is a genuine identity of the distinct local L1 classes. -/
theorem exists_joint_representative {A : Type*} [MeasurableSpace A]
    (z : ∀ k : ℕ, A → Lp Plane 1 (ballMeasure k))
    (hz : ∀ k, StronglyMeasurable (z k))
    (hcompat : ∀ (j k : ℕ) (hjk : j ≤ k) (t : A),
      LocalLpRestriction.restrict (ballMeasure_mono hjk) (z k t) = z j t) :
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
    · have hr : (LocalLpRestriction.restrict (ballMeasure_mono hjk) (z k t) : Plane → Plane) =ᵐ[ballMeasure j] z k t :=
        LocalLpRestriction.coeFn_restrict (ballMeasure_mono hjk) (z k t)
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

/-- The SAME joint function realizes continuous L1 classes on EVERY real
observation ball and agrees with each prescribed integer-ball class EVERYtime. -/
theorem exists_joint_continuous_all_local {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A]
    (z : ∀ k : ℕ, A → Lp Plane 1 (ballMeasure k)) (hz : ∀ k, Continuous (z k))
    (hcompat : ∀ (j k : ℕ) (hjk : j ≤ k) (t : A),
      LocalLpRestriction.restrict (ballMeasure_mono hjk) (z k t) = z j t) :
    ∃ U : A × Plane → Plane, StronglyMeasurable U ∧
      ∃ hU : ∀ (r : ℝ) (t : A), MemLp (fun x => U (t, x)) 1 (volume.restrict (ball (0 : Plane) r)),
        (∀ r, Continuous (fun t => (hU r t).toLp (fun x => U (t, x)))) ∧
        (∀ (k : ℕ) (t : A), (hU ((k : ℝ) + 1) t).toLp (fun x => U (t, x)) = z k t) := by
  obtain ⟨U, hUm, hs⟩ := exists_joint_representative z (fun k => (hz k).stronglyMeasurable) hcompat
  have hI (k : ℕ) (t : A) : MemLp (fun x => U (t, x)) 1 (ballMeasure k) :=
    (Lp.memLp (z k t)).ae_eq (hs k t).symm
  have hIe (k : ℕ) (t : A) : (hI k t).toLp (fun x => U (t, x)) = z k t := by
    apply Lp.ext
    exact (hI k t).coeFn_toLp.trans (hs k t)
  have hIc (k : ℕ) : Continuous (fun t => (hI k t).toLp (fun x => U (t, x))) := by
    simpa only [hIe] using hz k
  have hU (r : ℝ) (t : A) : MemLp (fun x => U (t, x)) 1 (volume.restrict (ball (0 : Plane) r)) := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact (hI k t).mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ (k : ℝ) + 1)) le_rfl)
  refine ⟨U, hUm, hU, ?_, ?_⟩
  · intro r
    obtain ⟨k, hk⟩ := exists_nat_gt r
    have hle : r ≤ (k : ℝ) + 1 := by linarith
    let H : Measure Plane := volume.restrict (ball (0 : Plane) r)
    have hleμ : H ≤ ballMeasure k := Measure.restrict_mono (ball_subset_ball hle) le_rfl
    have heq (t : A) : (hU r t).toLp (fun x => U (t, x)) =
        LocalLpRestriction.restrict hleμ ((hI k t).toLp (fun x => U (t, x))) :=
      (LocalLpRestriction.restrict_toLp hleμ (hI k t)).symm
    have hfun : (fun t => (hU r t).toLp (fun x => U (t, x))) =
        (LocalLpRestriction.restrict hleμ) ∘ (fun t => (hI k t).toLp (fun x => U (t, x))) := funext heq
    rw [hfun]
    exact (LocalLpRestriction.restrict hleμ).continuous.comp (hIc k)
  · exact hIe

end EulerLean.LocalL1JointRepresentative
