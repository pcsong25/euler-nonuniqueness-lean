import EulerLean.Patch.SupportComparisonBarrier
import EulerLean.Patch.SupportRadiusComparison
import EulerLean.Patch.SupportBarrierRatios

/-!
# Genuine scalar supersolution calculation for the support rate

Source: the three inverse-power ratios on PDF page 80. This algebraic
step turns actual small polynomial ratios and the stopped-radius bound
into the differential supersolution inequality. The ratio smallness,
actual barrier jets and uniform choice of the core threshold are supplied
by separate proved calculus, rather than inferred from this calculation.
-/

noncomputable section
namespace EulerLean.Patch.SupportBarrierSupersolution

open Set Filter MeasureTheory
open scoped Topology

/-- At an actual barrier value, the three ordinary forcing terms are
absorbed by the polynomial derivative. The coefficient terms use only
eta²<=R and the genuine stopped R<=1, retaining k+H as the cost. -/
theorem rate_le_polynomial_derivative {C η τ P R k H : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (hP : 0 < P)
    (hPR : P ≤ R) (hR1 : R ≤ 1) (hη2R : η ^ 2 ≤ R)
    (hk : 0 ≤ k) (hH : 0 ≤ H)
    (h1 : C * η * τ / P ^ 3 ≤ 1 / 15)
    (h2 : C * η ^ 3 * τ ^ 5 / P ^ 13 ≤ 1 / 15)
    (h3 : C * η ^ 2 * τ / P ≤ 1 / 15) :
    C * (η / R ^ 2 + η ^ 3 * τ ^ 4 / R ^ 12 + η ^ 2 * (1 + H) + k * R ^ 3) ≤
      (2 / 5 : ℝ) * R / τ + (1 + C) * (k + H) * R := by
  have hR : 0 < R := hP.trans_le hPR
  have hp3 : P ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hP.le hPR 3
  have hp13 : P ^ 13 ≤ R ^ 13 := pow_le_pow_left₀ hP.le hPR 13
  have h13 : C * η * τ ≤ (1 / 15 : ℝ) * R ^ 3 :=
    ((div_le_iff₀ (pow_pos hP 3)).mp h1).trans (mul_le_mul_of_nonneg_left hp3 (by norm_num))
  have h213 : C * η ^ 3 * τ ^ 5 ≤ (1 / 15 : ℝ) * R ^ 13 :=
    ((div_le_iff₀ (pow_pos hP 13)).mp h2).trans (mul_le_mul_of_nonneg_left hp13 (by norm_num))
  have h31 : C * η ^ 2 * τ ≤ (1 / 15 : ℝ) * R :=
    ((div_le_iff₀ hP).mp h3).trans (mul_le_mul_of_nonneg_left hPR (by norm_num))
  have hs1 : C * (η / R ^ 2) ≤ (1 / 15 : ℝ) * R / τ := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hR 2) hτ]
    nlinarith only [h13]
  have hs2 : C * (η ^ 3 * τ ^ 4 / R ^ 12) ≤ (1 / 15 : ℝ) * R / τ := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hR 12) hτ]
    nlinarith only [h213]
  have hs3 : C * η ^ 2 ≤ (1 / 15 : ℝ) * R / τ := by
    apply (le_div_iff₀ hτ).mpr
    exact h31
  have hR3 : R ^ 3 ≤ R := by
    calc
      _ = R ^ 2 * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right (pow_le_one₀ hR.le hR1) hR.le
      _ = _ := one_mul _
  have hcostk := mul_le_mul_of_nonneg_left hR3 (mul_nonneg hC hk)
  have hcostH := mul_le_mul_of_nonneg_left hη2R (mul_nonneg hC hH)
  have hτR : 0 ≤ R / τ := div_nonneg hR.le hτ.le
  have hcost : 0 ≤ (k + H) * R := mul_nonneg (add_nonneg hk hH) hR.le
  simp only [div_eq_mul_inv] at hs1 hs2 hs3 hτR ⊢
  nlinarith only [hs1, hs2, hs3, hcostk, hcostH, hτR, hcost]

/-- The derivative of the LITERAL source barrier satisfies the true
supersolution inequality once its three polynomial ratios are small.
All primitive and derivative laws are derived here, including merely
integrable costs. Uniform small-core ratio choice is a separate lemma. -/
theorem ae_supersolution_of_ratios {C Cb η spre T : ℝ} {k H : ℝ → ℝ}
    (hC : 0 ≤ C) (hCb : 1 ≤ Cb) (hη : 0 < η) (hη1 : η ≤ 1)
    (hT : 0 ≤ T) (hpre : 0 ≤ spre)
    (hi : Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hk : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t)
    (hH : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t)
    (hstop : ∀ t ∈ Icc (0 : ℝ) T, SupportComparisonBarrier.radius Cb (1 + C) η spre k H t ≤ 1)
    (hRatios : ∀ t ∈ Icc (0 : ℝ) T,
      let τ := 1 + spre + t
      let P := Cb * SupportScale.polynomialRadius η (spre + t)
      C * η * τ / P ^ 3 ≤ 1 / 15 ∧
        C * η ^ 3 * τ ^ 5 / P ^ 13 ≤ 1 / 15 ∧ C * η ^ 2 * τ / P ≤ 1 / 15) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      SupportRadiusComparison.rate C η (spre + t) (H t) (k t)
        (SupportComparisonBarrier.radius Cb (1 + C) η spre k H t) ≤
      deriv (SupportComparisonBarrier.radius Cb (1 + C) η spre k H) t := by
  have hD : 0 ≤ 1 + C := by linarith
  have hCbpos : 0 < Cb := zero_lt_one.trans_le hCb
  have hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t := by
    filter_upwards [hk, hH] with t hkt hHt
    exact add_nonneg hkt hHt
  filter_upwards [SupportComparisonBarrier.ae_hasDerivAt_radius hT hpre hi,
    hk.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    hH.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t hjet hkt hHt htime
  have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htime
  let τ := 1 + spre + t
  let P := Cb * SupportScale.polynomialRadius η (spre + t)
  let R := SupportComparisonBarrier.radius Cb (1 + C) η spre k H t
  have hP : 0 < P := by
    dsimp only [P, SupportScale.polynomialRadius]
    exact mul_pos hCbpos (mul_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos (by linarith [ht.1]) _))
  have hPR : P ≤ R := (SupportComparisonBarrier.radius_bounds hT hCbpos.le hD hη hpre
    hi hnn (le_refl (∫ s in 0..T, k s + H s)) ht).1
  have hCore : η ≤ R :=
    (SupportComparisonBarrier.core_le_polynomialRadius (elapsed := spre + t) hη hη1 (by linarith [ht.1])).trans
      ((le_mul_of_one_le_left (by
        unfold SupportScale.polynomialRadius
        exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith [ht.1]) _)) hCb).trans hPR)
  have hη2 : η ^ 2 ≤ R := (show η ^ 2 ≤ η by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]).trans hCore
  have hrat := hRatios t ht
  have hb := rate_le_polynomial_derivative hC (show 0 < τ by dsimp only [τ]; linarith [ht.1]) hP hPR
    (hstop t ht) hη2 hkt hHt hrat.1 hrat.2.1 hrat.2.2
  rw [hjet.deriv]
  simpa only [SupportRadiusComparison.rate, τ, R, add_assoc] using hb

/-- ONE small-core threshold is selected BEFORE every physical interval,
phase, coefficient function and time. The literal source barrier is an
actual AC supersolution and remains below the fixed support stop. -/
theorem exists_threshold {C Cb M stop : ℝ} (hC : 0 ≤ C) (hCb : 1 ≤ Cb) (hstop : 0 < stop) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ T spre : ℝ, 0 ≤ T → 0 ≤ spre → spre + T ≤ η ^ (-1 / 2 : ℝ) →
        ∀ k H : ℝ → ℝ,
        Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)) →
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t) →
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t) →
        (∫ s in 0..T, k s + H s) ≤ M →
        AbsolutelyContinuousOnInterval (SupportComparisonBarrier.radius Cb (1 + C) η spre k H) 0 T ∧
        (∀ t ∈ Icc (0 : ℝ) T, SupportComparisonBarrier.radius Cb (1 + C) η spre k H t < stop ∧
          SupportComparisonBarrier.radius Cb (1 + C) η spre k H t ≤ 1) ∧
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
          SupportRadiusComparison.rate C η (spre + t) (H t) (k t)
            (SupportComparisonBarrier.radius Cb (1 + C) η spre k H t) ≤
            deriv (SupportComparisonBarrier.radius Cb (1 + C) η spre k H) t) := by
  have hCbpos : 0 < Cb := zero_lt_one.trans_le hCb
  have hD : 0 ≤ 1 + C := by linarith
  obtain ⟨δs, hδs, hδs1, hsmall⟩ := SupportComparisonBarrier.exists_threshold
    (M := M) hCbpos.le hD (lt_min hstop zero_lt_one)
  obtain ⟨δr, hδr, _, hratios⟩ := SupportBarrierRatios.exists_threshold hC hCbpos
  refine ⟨min δs δr, lt_min hδs hδr, (min_le_left _ _).trans_lt hδs1, ?_⟩
  intro η hη hηη T spre hT hpre htime k H hi hk hH hbudget
  have hηs : η < δs := hηη.trans_le (min_le_left _ _)
  have hηr : η < δr := hηη.trans_le (min_le_right _ _)
  have hη1 : η ≤ 1 := hηs.le.trans hδs1.le
  have hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t := by
    filter_upwards [hk, hH] with t hkt hHt
    exact add_nonneg hkt hHt
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := hsmall η hη hηs T spre hT hpre htime k H hi hnn hbudget t ht
  refine ⟨SupportComparisonBarrier.absolutelyContinuous_radius hT hpre hi,
    fun t ht => ⟨(hs t ht).trans_le (min_le_left _ _), (hs t ht).le.trans (min_le_right _ _)⟩,
    ae_supersolution_of_ratios hC hCb hη hη1 hT hpre hi hk hH
      (fun t ht => (hs t ht).le.trans (min_le_right _ _)) ?_⟩
  intro t ht
  have he : 0 ≤ spre + t := by linarith [ht.1]
  have heη : spre + t ≤ η ^ (-1 / 2 : ℝ) := by linarith [ht.2]
  have hh := hratios η hη hηr (spre + t) he heη
  let τ := 1 + spre + t
  have hτ : 0 < τ := by dsimp only [τ]; linarith
  have h1 := SupportBarrierRatios.first_power_identity hCbpos hη hτ
  have h2 := SupportBarrierRatios.second_power_identity hCbpos hη hτ
  have h3 := SupportBarrierRatios.third_power_identity hCbpos hη hτ
  have hP : Cb * SupportScale.polynomialRadius η (spre + t) = Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ) := by
    dsimp only [SupportScale.polynomialRadius, τ]
    rw [add_assoc]
    ring
  dsimp only
  rw [hP]
  rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)] at h1
  rw [show (-13 : ℝ) = -(13 : ℝ) by norm_num, Real.rpow_neg (by positivity)] at h2
  rw [Real.rpow_ofNat] at h1 h2
  rw [Real.rpow_neg_one] at h3
  have hh1 := hh.1
  have hh2 := hh.2.1
  have hh3 := hh.2.2
  constructor
  · calc
      _ = C * (η * τ * ((Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ)) ^ 3)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by rw [h1]; simpa only [τ, add_assoc, mul_assoc] using hh1
  constructor
  · calc
      _ = C * (η ^ 3 * τ ^ 5 * ((Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ)) ^ 13)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by rw [h2]; simpa only [τ, add_assoc, mul_assoc] using hh2
  · calc
      _ = C * (η ^ 2 * τ * (Cb * η ^ (2 / 9 : ℝ) * τ ^ (2 / 5 : ℝ))⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by rw [h3]; simpa only [τ, add_assoc, mul_assoc] using hh3

end EulerLean.Patch.SupportBarrierSupersolution
