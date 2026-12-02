import EulerLean.Scales.Lemma31
import Mathlib.Order.Filter.Finite

/-!
# One large scale parameter before any cutoff

Source: the parameter selection after Lemma 3.1, PDF pp.22–23.
The exponent and finitely many polynomial degrees are fixed first. One `L`
then works for every index, without a finite approximation cutoff as input.
-/

noncomputable section

namespace EulerLean.Scales

open Filter
open scoped Topology

theorem eventually_scale_admissible {q : ℝ} (hq : 3 ≤ q) :
    ∀ᶠ L : ℝ in atTop, Real.log 8 ≤ L ∧ Real.log 2 ≤ 3 * alpha q * L := by
  have hc : 0 < 3 * alpha q := mul_pos (by norm_num) (alpha_pos hq)
  filter_upwards [eventually_ge_atTop (Real.log 8),
    eventually_ge_atTop (Real.log 2 / (3 * alpha q))] with L hL hsep
  exact ⟨hL, by simpa only [mul_comm L] using (div_le_iff₀ hc).mp hsep⟩

theorem weighted_time_majorant_tendsto {q : ℝ} (hq : 3 ≤ q) :
    Tendsto (fun L : ℝ => 490 * L * Real.exp (-delta q * L)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ)
    (delta q) (delta_pos hq)).const_mul 490
  simpa only [Real.rpow_one, mul_assoc, mul_zero] using ht

/-- Actual summable physical transition times vanish as L grows, with q fixed. -/
theorem weighted_time_sum_tendsto {q : ℝ} (hq : 3 ≤ q) :
    Tendsto (fun L : ℝ => ∑' n : ℕ, tau q L n * (1 + ell q L n)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (weighted_time_majorant_tendsto hq)
  · filter_upwards [eventually_scale_admissible hq] with L hL
    exact tsum_nonneg fun n =>
      mul_nonneg (tau_pos q L n).le (by have := ell_nonneg hq hL.1 n; linarith)
  · filter_upwards [eventually_scale_admissible hq] with L hL
    exact weighted_time_sum_le hq hL.1 hL.2

/-- The source order of choices: one L satisfies every requested uniform margin
and every index simultaneously, after fixing q and finitely many degrees. -/
theorem exists_one_large_L {q ε : ℝ} (hq : 3 ≤ q) (hε : 0 < ε)
    (degrees : Finset ℕ) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3 * alpha q * L ∧
      ScaleMarginsAt q L ∧
      (∀ m ∈ degrees, varianceMarginSup q L m < ε) ∧
      distanceMarginSup q L < ε ∧
      (∑' n : ℕ, tau q L n * (1 + ell q L n)) < ε := by
  have hm : ∀ᶠ L : ℝ in atTop, ∀ m ∈ degrees, varianceMarginSup q L m < ε := by
    apply (eventually_all_finset degrees).mpr
    intro m _hm
    exact (varianceMarginSup_tendsto hq m).eventually (gt_mem_nhds hε)
  have hd := (distanceMarginSup_tendsto hq).eventually (gt_mem_nhds hε)
  have ht := (weighted_time_sum_tendsto hq).eventually (gt_mem_nhds hε)
  have hcommon : ∀ᶠ L : ℝ in atTop,
      L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3 * alpha q * L ∧
        ScaleMarginsAt q L ∧ (∀ m ∈ degrees, varianceMarginSup q L m < ε) ∧
          distanceMarginSup q L < ε ∧
            (∑' n : ℕ, tau q L n * (1 + ell q L n)) < ε := by
    filter_upwards [eventually_ge_atTop L₀, eventually_scale_admissible hq, hm, hd, ht]
      with L hL₀ hL hm hd ht
    exact ⟨hL₀, hL.1, hL.2, (lemma_3_1 hq hL.1 hL.2).1, hm, hd, ht⟩
  exact hcommon.exists

end EulerLean.Scales
