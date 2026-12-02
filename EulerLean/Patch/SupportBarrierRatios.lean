import EulerLean.Patch.SupportScale

/-!
# The three literal support-barrier ratios on one small-core interval

Source: PDF page 80, visually checked against the frozen original. The
three ratios have core exponents 1/3, 1/9, and 16/9 and time exponents
-1/5, -1/5, and 3/5. The last time factor is genuinely controlled on
elapsed <= eta^(-1/2), giving exponent 133/90. One positive threshold is
chosen BEFORE every elapsed time. This is scalar barrier arithmetic,
not a support differential inequality or comparison conclusion.
-/

noncomputable section
namespace EulerLean.Patch.SupportBarrierRatios

open Set Filter
open scoped Topology

theorem negative_time_power_le {elapsed : ℝ} (he : 0 ≤ elapsed) :
    (1 + elapsed) ^ (-1 / 5 : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

/-- The positive time factor costs exactly eta^(-3/10), retaining the
strictly positive source exponent 16/9-3/10=133/90. -/
theorem third_factor_le {η elapsed : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (he : 0 ≤ elapsed) (heη : elapsed ≤ η ^ (-1 / 2 : ℝ)) :
    η ^ (16 / 9 : ℝ) * (1 + elapsed) ^ (3 / 5 : ℝ) ≤
      (2 : ℝ) ^ (3 / 5 : ℝ) * η ^ (133 / 90 : ℝ) := by
  have hlarge : 1 ≤ η ^ (-1 / 2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη hη1 (by norm_num)
  have htime : 1 + elapsed ≤ 2 * η ^ (-1 / 2 : ℝ) := by linarith
  have hp := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + elapsed) htime
    (by norm_num : (0 : ℝ) ≤ 3 / 5)
  calc
    _ ≤ η ^ (16 / 9 : ℝ) * (2 * η ^ (-1 / 2 : ℝ)) ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hη.le _)
    _ = (2 : ℝ) ^ (3 / 5 : ℝ) *
        (η ^ (16 / 9 : ℝ) * η ^ ((-1 / 2 : ℝ) * (3 / 5 : ℝ))) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hη.le _), ← Real.rpow_mul hη.le]
      ring
    _ = _ := by
      rw [← Real.rpow_add hη]
      congr 2
      norm_num

theorem tendsto_scaled_power_zero (K p : ℝ) (hp : 0 < p) :
    Tendsto (fun η : ℝ => K * η ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun η : ℝ => K * η ^ p) :=
    continuous_const.mul (Real.continuous_rpow_const hp.le)
  simpa only [Real.zero_rpow hp.ne', mul_zero] using
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- All three original source ratios are small on the SAME core range,
uniformly before every admissible elapsed time. Each margin is 1/15. -/
theorem exists_threshold {C Cb : ℝ} (hC : 0 ≤ C) (hCb : 0 < Cb) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ elapsed : ℝ, 0 ≤ elapsed → elapsed ≤ η ^ (-1 / 2 : ℝ) →
        C * Cb ^ (-3 : ℝ) * η ^ (1 / 3 : ℝ) * (1 + elapsed) ^ (-1 / 5 : ℝ) ≤ 1 / 15 ∧
        C * Cb ^ (-13 : ℝ) * η ^ (1 / 9 : ℝ) * (1 + elapsed) ^ (-1 / 5 : ℝ) ≤ 1 / 15 ∧
        C * Cb ^ (-1 : ℝ) * η ^ (16 / 9 : ℝ) * (1 + elapsed) ^ (3 / 5 : ℝ) ≤ 1 / 15 := by
  have h1 := (tendsto_scaled_power_zero (C * Cb ^ (-3 : ℝ)) (1 / 3) (by norm_num)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 15)
  have h2 := (tendsto_scaled_power_zero (C * Cb ^ (-13 : ℝ)) (1 / 9) (by norm_num)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 15)
  have h3 := (tendsto_scaled_power_zero (C * Cb ^ (-1 : ℝ) * (2 : ℝ) ^ (3 / 5 : ℝ))
    (133 / 90) (by norm_num)).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 15)
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and (h2.and h3))
  let η₀ := min (δ / 2) (1 / 2 : ℝ)
  have hη₀ : 0 < η₀ := lt_min (half_pos hδ) (by norm_num)
  refine ⟨η₀, hη₀, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro η hη hηη elapsed he heη
  have hηδ : η < δ := hηη.trans ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hη1 : η ≤ 1 := hηη.le.trans ((min_le_right _ _).trans (by norm_num))
  have hh := hsmall ⟨hη, hηδ⟩
  have ht := negative_time_power_le he
  have hc1 : 0 ≤ C * Cb ^ (-3 : ℝ) * η ^ (1 / 3 : ℝ) := by positivity
  have hc2 : 0 ≤ C * Cb ^ (-13 : ℝ) * η ^ (1 / 9 : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact ((mul_le_mul_of_nonneg_left ht hc1).trans_eq (mul_one _)).trans hh.1.le
  · exact ((mul_le_mul_of_nonneg_left ht hc2).trans_eq (mul_one _)).trans hh.2.1.le
  · have hp := mul_le_mul_of_nonneg_left (third_factor_le hη hη1 he heη)
      (show 0 ≤ C * Cb ^ (-1 : ℝ) by positivity)
    calc
      _ = (C * Cb ^ (-1 : ℝ)) * (η ^ (16 / 9 : ℝ) * (1 + elapsed) ^ (3 / 5 : ℝ)) := by ring
      _ ≤ (C * Cb ^ (-1 : ℝ)) * ((2 : ℝ) ^ (3 / 5 : ℝ) * η ^ (133 / 90 : ℝ)) := hp
      _ = C * Cb ^ (-1 : ℝ) * (2 : ℝ) ^ (3 / 5 : ℝ) * η ^ (133 / 90 : ℝ) := by ring
      _ ≤ _ := hh.2.2.le

/-- Genuine real-power algebra behind the three printed ratios, with
strictly positive bases before any negative power is manipulated. -/
theorem scaled_power_identity {Cb η τ : ℝ} (hCb : 0 < Cb) (hη : 0 < η) (hτ : 0 < τ)
    (a b z : ℝ) :
    η ^ a * τ ^ b * (Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ)) ^ z =
      Cb ^ z * η ^ (a + (2 / 9 : ℝ) * z) * τ ^ (b + (2 / 5 : ℝ) * z) := by
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _),
    Real.mul_rpow hCb.le (Real.rpow_nonneg hη.le _),
    ← Real.rpow_mul hη.le, ← Real.rpow_mul hτ.le]
  rw [Real.rpow_add hη, Real.rpow_add hτ]
  ring

theorem first_power_identity {Cb η τ : ℝ} (hCb : 0 < Cb) (hη : 0 < η) (hτ : 0 < τ) :
    η * τ * (Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ)) ^ (-3 : ℝ) =
      Cb ^ (-3 : ℝ) * η ^ (1 / 3 : ℝ) * τ ^ (-1 / 5 : ℝ) := by
  convert scaled_power_identity hCb hη hτ 1 1 (-3) using 1 <;> norm_num

theorem second_power_identity {Cb η τ : ℝ} (hCb : 0 < Cb) (hη : 0 < η) (hτ : 0 < τ) :
    η ^ 3 * τ ^ 5 * (Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ)) ^ (-13 : ℝ) =
      Cb ^ (-13 : ℝ) * η ^ (1 / 9 : ℝ) * τ ^ (-1 / 5 : ℝ) := by
  convert scaled_power_identity hCb hη hτ 3 5 (-13) using 1 <;> norm_num

theorem third_power_identity {Cb η τ : ℝ} (hCb : 0 < Cb) (hη : 0 < η) (hτ : 0 < τ) :
    η ^ 2 * τ * (Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ)) ^ (-1 : ℝ) =
      Cb ^ (-1 : ℝ) * η ^ (16 / 9 : ℝ) * τ ^ (3 / 5 : ℝ) := by
  convert scaled_power_identity hCb hη hτ 2 1 (-1) using 1 <;> norm_num

end EulerLean.Patch.SupportBarrierRatios
