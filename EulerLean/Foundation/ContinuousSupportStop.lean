import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Actual first-contact removal for a continuous scalar support size

The intermediate value theorem constructs a nonempty compact level set;
its actual minimum is the first contact. An improvement proved on EVERY
initial stopped interval therefore excludes contact. No first hitting
time, crossing, maximizing curve, support regularity or PDE conclusion is
assumed. The application must separately derive continuity and the
stopped improvement from its actual flow and estimates.
-/

namespace EulerLean.ContinuousSupportStop

open Set

/-- The first contact is obtained from IVT and the actual minimum of
the compact level set, rather than supplied as a crossing hypothesis. -/
theorem exists_first_contact {f : ℝ → ℝ} {T R : ℝ} (_hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (h0 : f 0 < R)
    (hbad : ∃ t ∈ Icc (0 : ℝ) T, R ≤ f t) :
    ∃ S ∈ Ioc (0 : ℝ) T, f S = R ∧ ∀ t ∈ Ico (0 : ℝ) S, f t < R := by
  let K : Set (Icc (0 : ℝ) T) := {t | f t = R}
  have hg : Continuous (fun t : Icc (0 : ℝ) T => f t) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hK : IsCompact K := (isClosed_singleton.preimage hg).isCompact
  have hne : K.Nonempty := by
    obtain ⟨t, ht, hRt⟩ := hbad
    obtain ⟨s, hs, hfs⟩ := (intermediate_value_Icc ht.1
      (hf.mono (Icc_subset_Icc le_rfl ht.2))) ⟨h0.le, hRt⟩
    exact ⟨⟨s, hs.1, hs.2.trans ht.2⟩, hfs⟩
  obtain ⟨S, hSK, hmin⟩ := hK.exists_isMinOn hne
    (f := fun t : Icc (0 : ℝ) T => (t : ℝ)) continuous_subtype_val.continuousOn
  have hSR : f S = R := hSK
  have hSzero : (S : ℝ) ≠ 0 := by
    intro heq
    exact (ne_of_lt h0) (by simpa only [heq] using hSR)
  have hSpos : 0 < (S : ℝ) := lt_of_le_of_ne S.property.1 (Ne.symm hSzero)
  refine ⟨S, ⟨hSpos, S.property.2⟩, hSR, ?_⟩
  intro t ht
  by_contra hn
  have hRt : R ≤ f t := le_of_not_gt hn
  have htT : t ≤ T := ht.2.le.trans S.property.2
  obtain ⟨q, hq, hqR⟩ := (intermediate_value_Icc ht.1
    (hf.mono (Icc_subset_Icc le_rfl htT))) ⟨h0.le, hRt⟩
  have hqK : (⟨q, hq.1, hq.2.trans htT⟩ : Icc (0 : ℝ) T) ∈ K := hqR
  have hSq : (S : ℝ) ≤ q := hmin hqK
  exact (not_le_of_gt ht.2) (hSq.trans hq.2)

/-- A genuine stopped-interval improvement removes the first stop.
The zero-length interval is handled directly from the initial bound. -/
theorem lt_of_stopped_improvement {f : ℝ → ℝ} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hf : ContinuousOn f (Icc 0 T)) (h0 : f 0 < R)
    (himprove : ∀ S ∈ Ioc (0 : ℝ) T, (∀ t ∈ Icc (0 : ℝ) S, f t ≤ R) → f S ≤ R / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, f t < R := by
  by_cases hzero : T = 0
  · subst T
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simpa only [ht0] using h0
  · intro t ht
    by_contra hn
    obtain ⟨S, hS, hSR, hprior⟩ := exists_first_contact hT hf h0 ⟨t, ht, le_of_not_gt hn⟩
    have hclosed : ∀ s ∈ Icc (0 : ℝ) S, f s ≤ R := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · exact (hprior s ⟨hs.1, hlt⟩).le
      · simpa only [heq] using hSR.le
    have hhalf := himprove S hS hclosed
    linarith

end EulerLean.ContinuousSupportStop
