import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# One almost-everywhere property from genuine interior interval certificates

A countable cover by rational-endpoint intervals assembles the SAME
property for the SAME real measure on the entire original open slab.
Every selected interval lies strictly inside physical time. The primary
restricted-measure union theorem is applied only after proving this
exact cover; no uncountable intersection of conull sets is used.

This supplies the local-transport AE jet assembly needed before the
endpoint-safe scalar FTC. It assumes genuine local AE certificates,
and asserts no derivative, local AC, moment equation or PDE by itself.
-/

noncomputable section
namespace EulerLean.InteriorIntervalAE
open Set MeasureTheory

theorem of_compact_interior {μ : Measure ℝ} {T : ℝ} {P : ℝ → Prop}
    (h : ∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, a < b →
      ∀ᵐ t ∂μ.restrict (Ioo a b), P t) :
    ∀ᵐ t ∂μ.restrict (Ioo 0 T), P t := by
  let J := {q : ℚ × ℚ // (0 : ℝ)<q.1 ∧ (q.1 : ℝ)<q.2 ∧ (q.2 : ℝ)<T}
  have he : Ioo (0 : ℝ) T=⋃ q : J, Ioo (q.val.1 : ℝ) (q.val.2 : ℝ) := by
    ext t
    constructor
    · intro ht
      obtain ⟨a,ha0,hat⟩ := exists_rat_btwn ht.1
      obtain ⟨b,htb,hbT⟩ := exists_rat_btwn ht.2
      exact mem_iUnion.mpr ⟨⟨(a,b),ha0,hat.trans htb,hbT⟩,hat,htb⟩
    · intro ht
      obtain ⟨q,hq⟩ := mem_iUnion.mp ht
      exact ⟨q.property.1.trans hq.1,hq.2.trans q.property.2.2⟩
  rw [he]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro q
  exact h q.val.1 ⟨q.property.1,q.property.2.1.trans q.property.2.2⟩
    q.val.2 ⟨q.property.1.trans q.property.2.1,q.property.2.2⟩ q.property.2.1

end EulerLean.InteriorIntervalAE
