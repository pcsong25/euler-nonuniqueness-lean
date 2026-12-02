import EulerLean.Patch.SourceNeutralPairRestriction

/-!
# A genuinely integrable global pair budget bounds every prefix

This optional analytic corollary has an EXPLICIT genuine whole-interval
L1 hypothesis on the actual literal pair budget. A numerical Bochner
integral bound alone does not supply that hypothesis. No future separation
is required: once real global L1 is independently available, positivity
restricts the SAME coefficients and SAME delta to every initial interval.

Thus these conclusions imply any corresponding pre-separation-failure
conditional numerical bounds. The actual source first-stop proof must
instead derive L1 locally under its provisional separation when global
L1 is unavailable. This lemma does not supply that local PDE argument.
-/

namespace EulerLean.Patch.FiniteSourceBudgetRestriction

open Set Filter MeasureTheory
open scoped Topology

theorem restrict {r T τ δ : ℝ} {b : Fin 2 → ℝ → Plane} {V : ℝ → Plane → Plane}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hi : Integrable (NeutralPairSourceNorms.budget r b V) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hb : (∫ t in 0..T, NeutralPairSourceNorms.budget r b V t) ≤ δ) :
    Integrable (NeutralPairSourceNorms.budget r b V) ((volume : Measure ℝ).restrict (Icc 0 τ)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 τ)), 0 ≤ NeutralPairSourceNorms.budget r b V t) ∧
      0 ≤ (∫ t in 0..τ, NeutralPairSourceNorms.budget r b V t) ∧
      (∫ t in 0..τ, NeutralPairSourceNorms.budget r b V t) ≤ δ :=
  Euler.IntervalFlowRestriction.nonneg_budget_restrict hτ hτT hi
    (Eventually.of_forall (SourceNeutralPairRestriction.budget_nonneg r b V)) hb

/-- These unconditional prefix bounds may in particular be applied at
every interval preceding separation failure. The norm functions contain
no interval endpoint parameter, so none is redefined on restriction. -/
theorem all_prefixes {r T A₀ δ : ℝ} {b : Fin 2 → ℝ → Plane} {V : ℝ → Plane → Plane}
    (hi : Integrable (NeutralPairSourceNorms.budget r b V) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hsup : ∀ t ∈ Icc (0 : ℝ) T, NeutralPairSourceNorms.spatialNorm r b V t ≤ A₀)
    (hb : (∫ t in 0..T, NeutralPairSourceNorms.budget r b V t) ≤ δ) :
    ∀ τ ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Icc (0 : ℝ) τ, NeutralPairSourceNorms.spatialNorm r b V t ≤ A₀) ∧
      Integrable (NeutralPairSourceNorms.budget r b V) ((volume : Measure ℝ).restrict (Icc 0 τ)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 τ)), 0 ≤ NeutralPairSourceNorms.budget r b V t) ∧
      0 ≤ (∫ t in 0..τ, NeutralPairSourceNorms.budget r b V t) ∧
      (∫ t in 0..τ, NeutralPairSourceNorms.budget r b V t) ≤ δ := by
  intro τ hτ
  exact ⟨fun t ht => hsup t ⟨ht.1, ht.2.trans hτ.2⟩, restrict hτ.1 hτ.2 hi hb⟩

end EulerLean.Patch.FiniteSourceBudgetRestriction
