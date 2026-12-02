import EulerLean.Patch.WienerNormalRemainder
import EulerLean.Patch.WienerReciprocalDifference

/-!
# Both tame derivative-loss terms for the actual radial normal remainder

Source PDF p.84, (7.16). The existing array reconstructs the ACTUAL
r_theta/(1+r)-r_theta. Subtracting its actual convolution uses the proved
reciprocal resolvent/difference, true derivative coefficient linearity and
axis norms. Every remainder, difference and product is genuinely summable
before its norms are compared. The first-order estimate retains BOTH
(S1f+S1g)*D2 and (S2f+S2g)*D1, with explicit constants16 and4.

Here the first-order graph norms are <=1/2, within the source's small graph
regime. No second-order smallness is assumed. The reciprocal difference
itself needs only zero-order smallness, as stated separately. This proves
the normal-factor contribution; the full contour remainder, chart
composition and contour evolution remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.WienerNormalDifference
open CircularMultiplier WienerConvolution WienerLogSeries WienerLogDifference
open FourierAngularDerivative WienerDividedDifferenceFunctions WienerNormalRemainder

theorem firstAxis_sub (f g : ℤ → ℂ) : firstAxis f - firstAxis g = firstAxis (f - g) := by
  funext p
  simp only [firstAxis, Pi.sub_apply, sub_mul]

theorem derivative_sub (f g : ℤ → ℂ) : derivativeCoefficients f - derivativeCoefficients g =
    derivativeCoefficients (f - g) := by
  funext m
  simp only [derivativeCoefficients, Pi.sub_apply, mul_sub]

theorem firstAxis_derivative_sub (f g : ℤ → ℂ) :
    firstAxis (derivativeCoefficients f) - firstAxis (derivativeCoefficients g) =
      firstAxis (derivativeCoefficients (f - g)) := by rw [firstAxis_sub, derivative_sub]

theorem pair_reciprocal_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 1 m * ‖g m‖))
    (hfs : wienerNorm ρ 0 f ≤ 1 / 2) (hgs : wienerNorm ρ 0 g ≤ 1 / 2) :
    pairWienerNorm ρ 0 (WienerReciprocalSeries.remainder (firstAxis f) - WienerReciprocalSeries.remainder (firstAxis g)) ≤
      4 * wienerNorm ρ 0 (f - g) ∧
    pairWienerNorm ρ 1 (WienerReciprocalSeries.remainder (firstAxis f) - WienerReciprocalSeries.remainder (firstAxis g)) ≤
      4 * wienerNorm ρ 1 (f - g) + 8 * (wienerNorm ρ 1 f + wienerNorm ρ 1 g) * wienerNorm ρ 0 (f - g) := by
  have hf0 := (summable_lower (k := 0) hf).1
  have hg0 := (summable_lower (k := 0) hg).1
  have hd1 := weighted_sub (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) f g hf hg
  have hd0 := (summable_lower (k := 0) hd1).1
  have hF1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hf
  have hG1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hg
  have hF0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hf0
  have hG0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hg0
  have hD1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hd1
  have hD0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hd0
  have hl := pair_weight_laws hρ
  have hdom (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    unfold pairWeight
    simp only [pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  have hsF : coefficientNorm (pairWeight ρ 0) (firstAxis f) ≤ 1 / 2 := hF0.2.trans_le hfs
  have hsG : coefficientNorm (pairWeight ρ 0) (firstAxis g) ≤ 1 / 2 := hG0.2.trans_le hgs
  have hR := WienerReciprocalDifference.tame_difference _ _ hl.1 hdom hl.2.2.1 hl.2.2.2
    (firstAxis f) (firstAxis g) hF1.1 hG1.1 hsF hsG
  have h0 := hR.2.2.1
  have h1 := hR.2.2.2
  change pairWienerNorm ρ 0 _ ≤ 4 * pairWienerNorm ρ 0 _ at h0
  change pairWienerNorm ρ 1 _ ≤ 4 * pairWienerNorm ρ 1 _ +
    8 * (pairWienerNorm ρ 1 _ + pairWienerNorm ρ 1 _) * pairWienerNorm ρ 0 _ at h1
  rw [firstAxis_sub, hD0.2] at h0
  rw [firstAxis_sub, hD1.2, hD0.2, hF1.2, hG1.2] at h1
  exact ⟨h0, h1⟩

theorem tame_normal_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 1 p * ‖(coefficients f - coefficients g) p‖) ∧
      pairWienerNorm ρ 1 (coefficients f - coefficients g) ≤
        16 * (wienerNorm ρ 1 f + wienerNorm ρ 1 g) * wienerNorm ρ 2 (f - g) +
          4 * (wienerNorm ρ 2 f + wienerNorm ρ 2 g) * wienerNorm ρ 1 (f - g) := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hg1 := (summable_lower (k := 1) hg).1
  have hf0 := (summable_lower (k := 0) hf1).1
  have hg0 := (summable_lower (k := 0) hg1).1
  have hsF := ((summable_lower (k := 0) hf1).2).trans hfs
  have hsG := ((summable_lower (k := 0) hg1).2).trans hgs
  have hdiff2 := weighted_sub (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) f g hf hg
  have hdiff1 := (summable_lower (k := 1) hdiff2).1
  have hdiff0 := (summable_lower (k := 0) hdiff1).1
  have hD (k : ℕ) (F : ℤ → ℂ) (hF : Summable (fun m => weight ρ (k + 1) m * ‖F m‖)) :=
    TwoAngleVelocityRow.firstAxis_weighted ρ k (derivative_weighted k hF).1
  have hF1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hf1
  have hG1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hg1
  have hF0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hf0
  have hG0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hg0
  have hRF := reciprocal_pair_bounds hρ hF1.1 (hF0.2.trans_le hsF)
  have hRG := reciprocal_pair_bounds hρ hG1.1 (hG0.2.trans_le hsG)
  have hl := pair_weight_laws hρ
  have hdom (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    unfold pairWeight
    simp only [pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  have hP := product_difference_bounds _ _ hl.1 hdom hl.2.2.1 hl.2.2.2
    (firstAxis (derivativeCoefficients f)) (firstAxis (derivativeCoefficients g))
    (WienerReciprocalSeries.remainder (firstAxis f)) (WienerReciprocalSeries.remainder (firstAxis g))
    (hD 0 f hf1).1 (hD 1 f hf).1 (hD 0 g hg1).1 (hD 1 g hg).1
    hRF.1 hRF.2.1 hRG.1 hRG.2.1
  have hRdiff := pair_reciprocal_difference hρ hf1 hg1 hsF hsG
  have hN (k : ℕ) (F : ℤ → ℂ) : 0 ≤ wienerNorm ρ k F :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _))
  have hPN (k : ℕ) (F : ℤ × ℤ → ℂ) : 0 ≤ pairWienerNorm ρ k F :=
    tsum_nonneg (fun p => mul_nonneg (pairWeight_pos ρ k p).le (norm_nonneg _))
  have hD0f : pairWienerNorm ρ 0 (firstAxis (derivativeCoefficients f)) ≤ wienerNorm ρ 1 f :=
    (hD 0 f hf1).2.trans_le (derivative_weighted 0 hf1).2
  have hD1f : pairWienerNorm ρ 1 (firstAxis (derivativeCoefficients f)) ≤ wienerNorm ρ 2 f :=
    (hD 1 f hf).2.trans_le (derivative_weighted 1 hf).2
  have hD0diff : pairWienerNorm ρ 0
      (firstAxis (derivativeCoefficients f) - firstAxis (derivativeCoefficients g)) ≤ wienerNorm ρ 1 (f - g) := by
    rw [firstAxis_derivative_sub]
    exact (hD 0 (f - g) hdiff1).2.trans_le (derivative_weighted 0 hdiff1).2
  have hD1diff : pairWienerNorm ρ 1
      (firstAxis (derivativeCoefficients f) - firstAxis (derivativeCoefficients g)) ≤ wienerNorm ρ 2 (f - g) := by
    rw [firstAxis_derivative_sub]
    exact (hD 1 (f - g) hdiff2).2.trans_le (derivative_weighted 1 hdiff2).2
  have hR0g : pairWienerNorm ρ 0 (WienerReciprocalSeries.remainder (firstAxis g)) ≤ 2 * wienerNorm ρ 1 g := by
    have hb := hRG.2.2.1
    rw [hG0.2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (summable_lower (k := 0) hg1).2 (by norm_num))
  have hR1g : pairWienerNorm ρ 1 (WienerReciprocalSeries.remainder (firstAxis g)) ≤ 4 * wienerNorm ρ 1 g := by
    simpa only [hG1.2] using hRG.2.2.2
  have hb := hP.2.2.2
  change pairWienerNorm ρ 1 (coefficients f - coefficients g) ≤ _ at hb
  have hEstimate : pairWienerNorm ρ 1 (coefficients f - coefficients g) ≤
      (wienerNorm ρ 2 f * (4 * wienerNorm ρ 0 (f - g)) +
        wienerNorm ρ 1 f * (4 * wienerNorm ρ 1 (f - g) +
          8 * (wienerNorm ρ 1 f + wienerNorm ρ 1 g) * wienerNorm ρ 0 (f - g))) +
        (wienerNorm ρ 2 (f - g) * (2 * wienerNorm ρ 1 g) +
          wienerNorm ρ 1 (f - g) * (4 * wienerNorm ρ 1 g)) := by
    apply hb.trans
    exact add_le_add
      (add_le_add (mul_le_mul hD1f hRdiff.1 (hPN _ _) (hN _ _))
        (mul_le_mul hD0f hRdiff.2 (hPN _ _) (hN _ _)))
      (add_le_add (mul_le_mul hD1diff hR0g (hPN _ _) (hN _ _))
        (mul_le_mul hD0diff hR1g (hPN _ _) (hN _ _)))
  refine ⟨hP.2.1, hEstimate.trans ?_⟩
  have h01 := (summable_lower (k := 0) hdiff1).2
  have h12 := (summable_lower (k := 1) hdiff2).2
  have hm0 : wienerNorm ρ 0 (f - g) ≤ wienerNorm ρ 2 (f - g) := h01.trans h12
  have hquad : wienerNorm ρ 1 f * (wienerNorm ρ 1 f + wienerNorm ρ 1 g) * wienerNorm ρ 0 (f - g) ≤
      (1 / 2) * (wienerNorm ρ 1 f + wienerNorm ρ 1 g) * wienerNorm ρ 2 (f - g) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hfs (add_nonneg (hN 1 f) (hN 1 g))) hm0 (hN _ _)
      (mul_nonneg (by norm_num) (add_nonneg (hN 1 f) (hN 1 g)))
  nlinarith only [mul_le_mul_of_nonneg_left h01 (hN 2 f),
    mul_le_mul_of_nonneg_left h12 (hN 1 f), mul_le_mul_of_nonneg_left h12 (hN 1 g),
    hquad, mul_nonneg (hN 2 g) (hN 1 (f - g)),
    mul_nonneg (hN 1 f) (hN 2 (f - g)),
    mul_nonneg (hN 1 g) (hN 2 (f - g))]

end EulerLean.Patch.WienerNormalDifference
