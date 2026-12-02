import EulerLean.Scales.UniformMargins

/-!
# Lemma 3.1: uniform scale margins

The two transparent propositions below collect the actual conclusions of
Lemma 3.1, PDF pages 22–23. `ScaleMarginsAt` contains the conclusions at one
admissible `L`; `UniformScaleMargins` contains the bounds and limits with `q`
fixed before `L` varies. Every field is constructed from kernel-checked proofs.

The tails `k > n` are reindexed as `k = n+1+j`, with `j : ℕ`. Suprema are the
literal real indexed suprema over the infinite hierarchy. Their boundedness
on `L ≥ log 8` is proved in `UniformMargins`; the pointwise bounds included
here additionally state the uniform quantifier order without relying on a
totalized supremum. No finite approximation cutoff occurs in these results.
-/

noncomputable section

open Filter
open scoped Topology

namespace EulerLean.Scales

/-- The conclusions of Lemma 3.1 at a single admissible value of L. -/
structure ScaleMarginsAt (q L : ℝ) : Prop where
  /-- The equality in (3.4). -/
  logarithmicTime : ∀ n : ℕ,
    ell q L n = L * (4 + 8 * alpha q * (n : ℝ) ^ 2 + 2 * nu q * (2 * (n : ℝ) + 1)) +
      4 * Real.log (1 - radialRatio L n)
  /-- The upper bound in (3.4). -/
  comparisonTime : ∀ n : ℕ, 1 + ell q L n ≤ 10 * L * ((n : ℝ) + 1) ^ 2
  /-- Equation (3.5), with k = n+1+j. -/
  weightedTimeTail : ∀ n : ℕ,
    (∑' j : ℕ, tau q L (n + 1 + j) * (1 + ell q L (n + 1 + j)) / tau q L n) ≤
      120 * L * ((n : ℝ) + 2) ^ 2 * Real.exp (-alpha q * L * (2 * (n : ℝ) + 1))
  /-- Equation (3.6). -/
  totalPhysicalTime :
    (∑' n : ℕ, tau q L n * (1 + ell q L n)) ≤ 490 * L * Real.exp (-delta q * L)
  /-- Equation (3.7), including its exact prefactor. -/
  forcingComparison : ∀ n : ℕ,
    eta q L n ^ 2 / epsilon q L n = (1 - radialRatio L n) ^ 4 *
      Real.exp (-L * (16 + 2 * E q +
        2 * alpha q * ((n : ℝ) - nu q / alpha q) ^ 2))
  /-- The first equality in (3.9). -/
  varianceSupport : ∀ n : ℕ,
    eta q L n ^ 2 / tau q L n = etaStar q L ^ 2 * d q L n ^ (9 * delta q)
  /-- The second equality in (3.9). -/
  halfPowerSupport : ∀ n : ℕ,
    eta q L n ^ (1 / 2 : ℝ) / tau q L n =
      etaStar q L ^ (1 / 2 : ℝ) * d q L n ^ (3 * delta q / 2)
  /-- The inequality in (3.9). -/
  halfPowerSupportBound : ∀ n : ℕ, eta q L n ^ (1 / 2 : ℝ) / tau q L n ≤ 1
  /-- The stated physical-time interpretation of (3.9). -/
  physicalTimeInSupportInterval : ∀ n : ℕ, 1 / tau q L n ≤ eta q L n ^ (-1 / 2 : ℝ)

/-- The uniform bounds and limits of Lemma 3.1, with q fixed first. -/
structure UniformScaleMargins (q : ℝ) : Prop where
  /-- The pointwise form of (3.8), with C chosen before L and n. -/
  variancePolynomialBound : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, Real.log 8 ≤ L → ∀ n : ℕ,
      (1 + ell q L n) ^ m * eta q L n ^ 2 / epsilon q L n ≤
        C * L ^ m * Real.exp (-(16 + 2 * E q) * L)
  /-- The literal supremum bound in (3.8). -/
  varianceSupremumBound : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, Real.log 8 ≤ L →
      varianceMarginSup q L m ≤ C * L ^ m * Real.exp (-(16 + 2 * E q) * L)
  /-- The literal supremum limit in (3.8). -/
  varianceSupremumLimit : ∀ m : ℕ,
    Tendsto (fun L : ℝ => varianceMarginSup q L m) atTop (𝓝 0)
  /-- The pointwise distance margin proved on PDF page 23. -/
  distanceBound : ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, Real.log 8 ≤ L → ∀ n : ℕ,
      (1 + ell q L n) / Real.sqrt (D q L n) ≤ C * L * Real.exp (-L / 2)
  /-- The literal supremum bound for the distance margin. -/
  distanceSupremumBound : ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, Real.log 8 ≤ L → distanceMarginSup q L ≤ C * L * Real.exp (-L / 2)
  /-- The literal supremum limit for the distance margin. -/
  distanceSupremumLimit : Tendsto (fun L : ℝ => distanceMarginSup q L) atTop (𝓝 0)

theorem uniform_scale_margins {q : ℝ} (hq : 3 ≤ q) : UniformScaleMargins q where
  variancePolynomialBound := exists_variance_polynomial_bound hq
  varianceSupremumBound := exists_variance_sup_bound hq
  varianceSupremumLimit := varianceMarginSup_tendsto hq
  distanceBound := exists_distance_margin_bound hq
  distanceSupremumBound := exists_distance_sup_bound hq
  distanceSupremumLimit := distanceMarginSup_tendsto hq

/-- Source Lemma 3.1, with its original admissibility hypotheses and constants. -/
theorem lemma_3_1 {q L : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3 * alpha q * L) : ScaleMarginsAt q L ∧ UniformScaleMargins q := by
  have hL0 := L_pos_of_log_eight_le hL
  constructor
  · exact {
      logarithmicTime := ell_eq hq hL0
      comparisonTime := one_add_ell_le hq hL
      weightedTimeTail := weighted_time_tail_le hq hL hsep
      totalPhysicalTime := weighted_time_sum_le hq hL hsep
      forcingComparison := eta_sq_div_epsilon_eq hq hL0
      varianceSupport := eta_sq_div_tau_eq q L
      halfPowerSupport := eta_half_div_tau_eq q L
      halfPowerSupportBound := eta_half_div_tau_le_one hq hL0.le
      physicalTimeInSupportInterval := inv_tau_le_eta_neg_half hq hL0.le }
  · exact uniform_scale_margins hq

end EulerLean.Scales
