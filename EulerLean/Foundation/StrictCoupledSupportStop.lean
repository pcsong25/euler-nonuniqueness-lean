import EulerLean.Foundation.CoupledSupportStop

/-!
# Simultaneous first-contact removal using only strict past bounds

Source: the exterior estimates checked before the first separation
failure in Lemma3.3, PDF page25. The actual first contact supplies STRICT
bounds on its past and weak bounds at its endpoint. It is enough to prove
both improvements in exactly that situation. No estimate is demanded
after an earlier boundary touch followed by reentry, and no first contact
or crossing is supplied as a hypothesis.
-/

namespace EulerLean.CoupledSupportStop

open Set

theorem lt_of_strict_past_improvement {f g : ℝ → ℝ} {T R K : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hK : 0 < K)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hf0 : f 0 < R) (hg0 : g 0 < K)
    (himprove : ∀ S ∈ Ioc (0 : ℝ) T,
      (∀ t ∈ Ico (0 : ℝ) S, f t < R ∧ g t < K) →
      (f S ≤ R ∧ g S ≤ K) → f S ≤ R / 2 ∧ g S ≤ K / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, f t < R ∧ g t < K := by
  have hc : ContinuousOn (monitor f g R K) (Icc 0 T) :=
    (hf.div_const R).sup (hg.div_const K)
  have hzero : monitor f g R K 0 < 1 :=
    max_lt_iff.mpr ⟨(div_lt_one hR).mpr hf0, (div_lt_one hK).mpr hg0⟩
  have hm : ∀ t ∈ Icc (0 : ℝ) T, monitor f g R K t < 1 := by
    intro t ht
    by_contra hn
    obtain ⟨S, hS, hcontact, hpast⟩ := ContinuousSupportStop.exists_first_contact hT hc hzero
      ⟨t, ht, le_of_not_gt hn⟩
    have hbefore (s : ℝ) (hs : s ∈ Ico (0 : ℝ) S) : f s < R ∧ g s < K :=
      ⟨(div_lt_one hR).mp ((le_max_left _ _).trans_lt (hpast s hs)),
        (div_lt_one hK).mp ((le_max_right _ _).trans_lt (hpast s hs))⟩
    have hend : f S ≤ R ∧ g S ≤ K :=
      ⟨(div_le_one hR).mp ((le_max_left _ _).trans hcontact.le),
        (div_le_one hK).mp ((le_max_right _ _).trans hcontact.le)⟩
    have hh := himprove S hS hbefore hend
    have hhalf : monitor f g R K S ≤ (1 : ℝ) / 2 := by
      apply max_le
      · apply (div_le_iff₀ hR).mpr
        linarith only [hh.1]
      · apply (div_le_iff₀ hK).mpr
        linarith only [hh.2]
    linarith only [hhalf, hcontact]
  intro t ht
  exact ⟨(div_lt_one hR).mp ((le_max_left _ _).trans_lt (hm t ht)),
    (div_lt_one hK).mp ((le_max_right _ _).trans_lt (hm t ht))⟩

end EulerLean.CoupledSupportStop
