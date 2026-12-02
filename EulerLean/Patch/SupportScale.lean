import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The source support scale and one uniform small-core threshold

Source: the comparison radius after (7.9), PDF page 80. Its polynomial
factor eta^(2/9)(1+elapsed)^(2/5) is bounded by a fixed multiple of
eta^(1/45) throughout elapsed <= eta^(-1/2). A genuine zero limit then
chooses ONE threshold before all elapsed times. The differential support
comparison and its application to the actual transported support remain
separate obligations; this is the exact scalar scale calculation.
-/

namespace EulerLean.Patch.SupportScale

open Set Filter
open scoped Topology

noncomputable def polynomialRadius (η elapsed : ℝ) : ℝ :=
  η ^ (2 / 9 : ℝ) * (1 + elapsed) ^ (2 / 5 : ℝ)

theorem polynomialRadius_le {η elapsed : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (he : 0 ≤ elapsed) (heη : elapsed ≤ η ^ (-1 / 2 : ℝ)) :
    polynomialRadius η elapsed ≤ (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) := by
  have hlarge : 1 ≤ η ^ (-1 / 2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη hη1 (by norm_num)
  have hb : 1 + elapsed ≤ 2 * η ^ (-1 / 2 : ℝ) := by linarith
  have hp := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + elapsed) hb
    (by norm_num : (0 : ℝ) ≤ 2 / 5)
  calc
    _ ≤ η ^ (2 / 9 : ℝ) * (2 * η ^ (-1 / 2 : ℝ)) ^ (2 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hη.le _)
    _ = (2 : ℝ) ^ (2 / 5 : ℝ) *
        (η ^ (2 / 9 : ℝ) * η ^ ((-1 / 2 : ℝ) * (2 / 5 : ℝ))) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hη.le _), ← Real.rpow_mul hη.le]
      ring
    _ = _ := by
      rw [← Real.rpow_add hη]
      congr 2
      norm_num

theorem tendsto_smallPower_zero (C : ℝ) :
    Tendsto (fun η : ℝ => C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun η : ℝ => C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 45))
  simpa only [Real.zero_rpow (by norm_num : (1 / 45 : ℝ) ≠ 0), mul_zero] using
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The core threshold is fixed BEFORE all admissible elapsed times.
This supplies both initial support preparation and the final uniform
small-radius calculation once the actual comparison has been proved. -/
theorem exists_threshold {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ elapsed : ℝ, 0 ≤ elapsed → elapsed ≤ η ^ (-1 / 2 : ℝ) →
        C * polynomialRadius η elapsed < R := by
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_smallPower_zero C).eventually_lt_const hR)
  let η₀ := min (δ / 2) (1 / 2 : ℝ)
  have hη₀ : 0 < η₀ := lt_min (half_pos hδ) (by norm_num)
  refine ⟨η₀, hη₀, (min_le_right _ _).trans_lt (by norm_num), fun η hη hηη elapsed he heη => ?_⟩
  have hηδ : η < δ := hηη.trans ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hη1 : η ≤ 1 := hηη.le.trans ((min_le_right _ _).trans (by norm_num))
  have hh : C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < R := hsmall ⟨hη, hηδ⟩
  exact (mul_le_mul_of_nonneg_left (polynomialRadius_le hη hη1 he heη) hC).trans_lt
    (by simpa only [mul_assoc] using hh)

end EulerLean.Patch.SupportScale
