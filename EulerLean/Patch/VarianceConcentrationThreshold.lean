import EulerLean.Patch.VarianceConcentration

/-!
# One core-radius threshold before all transported data

The actual logarithmic coefficient tends to zero with the geometric
radius and stability constant fixed first. A single positive threshold
therefore supplies both smallness conditions in the normalized variance
theorem, before choosing any density, flow, phase or physical time.
-/

namespace EulerLean.Patch.VarianceConcentrationThreshold

open Set Filter
open scoped Topology

theorem exists_threshold {r : ℝ} (hr : 0 < r) (m ell C0 : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ η₀ < r ∧
      ∀ η : ℝ, 0 < η → η < η₀ →
        0 ≤ 4 * r ^ 2 / Real.log (r / η) ∧
        4 * r ^ 2 / Real.log (r / η) ≤ 1 ∧
        2 * VarianceConcentration.stabilityConstant m ell C0 *
          (4 * r ^ 2 / Real.log (r / η)) ≤ 1 / 2 := by
  have hunit := (VarianceDeficit.tendsto_source_coefficient_zero hr).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1)
  have hsmall := CorrectedEnergyAbsorption.eventually_small_coefficient hr
    (VarianceConcentration.stabilityConstant m ell C0)
  obtain ⟨δ, hδ, hprop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hunit.and hsmall)
  let η₀ := min (δ / 2) (min (1 / 2 : ℝ) (r / 2))
  have hη₀ : 0 < η₀ := lt_min (half_pos hδ) (lt_min (by norm_num) (half_pos hr))
  have hηδ : η₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηone : η₀ < 1 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hηr : η₀ < r := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  refine ⟨η₀, hη₀, hηone, hηr, fun η hη hηη => ?_⟩
  have hp := hprop ⟨hη, hηη.trans hηδ⟩
  have hlog : 0 < Real.log (r / η) := Real.log_pos ((one_lt_div hη).mpr (hηη.trans hηr))
  exact ⟨div_nonneg (by positivity) hlog.le, hp.1.le, hp.2.le⟩

end EulerLean.Patch.VarianceConcentrationThreshold
