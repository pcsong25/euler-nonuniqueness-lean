import EulerLean.Patch.NormalQuotientCoefficients

/-!
# No-derivative-loss difference for the actual radial normal quotient

Source PDF pp.82--84. The actual pair remainder is the convolution of
firstAxis(r_theta) with the nonconstant reciprocal series. Genuine
zero-order product subtraction, the proved reciprocal difference and
actual derivative coefficient linearity give the low-order estimate
`||DeltaQ||_0 <= 4*(E1f+E1g)*||f - g||_1`.

Every reciprocal, derivative and product difference is genuinely weighted
summable BEFORE factorization and comparison. The actual beta-zero
restriction transfers the pair estimate to the SAME one-angle remainder
from NormalQuotientCoefficients, without a beta-support or Fourier
injectivity assumption. Adding the actual derivative gives
`||DeltaS||_0 <= (1+4*(E1f+E1g))*||f - g||_1 <= 5*||f - g||_1`.

ONLY first-order weighted summability and E1f,E1g<=1/2 are used. No second
input derivative or second-order smallness is required. The previous
one-angle module proves that S reconstructs the literal r_theta/(1+r)
when its stated regularity holds. No contour PDE is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.NormalQuotientZeroDifference
open CircularMultiplier WienerConvolution WienerLogDifference WienerLogSeries
open FourierAngularDerivative WienerNormalRemainder WienerDividedDifferenceFunctions

theorem pair_zero_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 1 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖(coefficients f - coefficients g) p‖) ∧
      pairWienerNorm ρ 0 (coefficients f - coefficients g) ≤
        4 * (wienerNorm ρ 1 f+wienerNorm ρ 1 g) * wienerNorm ρ 1 (f - g) := by
  have hf0 := summable_lower (k := 0) hf
  have hg0 := summable_lower (k := 0) hg
  have hd1 := weighted_sub (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) f g hf hg
  have hd0 := summable_lower (k := 0) hd1
  have hF1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hf
  have hG1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hg
  have hF0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hf0.1
  have hG0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hg0.1
  have hRF := reciprocal_pair_bounds hρ hF1.1 (hF0.2.trans_le (hf0.2.trans hfs))
  have hRG := reciprocal_pair_bounds hρ hG1.1 (hG0.2.trans_le (hg0.2.trans hgs))
  have hDf := TwoAngleVelocityRow.firstAxis_weighted ρ 0 (derivative_weighted 0 hf).1
  have hDg := TwoAngleVelocityRow.firstAxis_weighted ρ 0 (derivative_weighted 0 hg).1
  have hDd := TwoAngleVelocityRow.firstAxis_weighted ρ 0 (derivative_weighted 0 hd1).1
  have hRd := WienerNormalDifference.pair_reciprocal_difference hρ hf hg (hf0.2.trans hfs) (hg0.2.trans hgs)
  have hRdiff := weighted_sub (pairWeight ρ 0) (fun p => (pairWeight_pos ρ 0 p).le)
    _ _ hRF.1 hRG.1
  have hDdiff := weighted_sub (pairWeight ρ 0) (fun p => (pairWeight_pos ρ 0 p).le)
    _ _ hDf.1 hDg.1
  have hP := pair_zero_convolution hρ (firstAxis (derivativeCoefficients f))
    (WienerReciprocalSeries.remainder (firstAxis f)-WienerReciprocalSeries.remainder (firstAxis g)) hDf.1 hRdiff
  have hQ := pair_zero_convolution hρ (firstAxis (derivativeCoefficients f)-firstAxis (derivativeCoefficients g))
    (WienerReciprocalSeries.remainder (firstAxis g)) hDdiff hRG.1
  have hsum := weighted_add (pairWeight ρ 0) (fun p => (pairWeight_pos ρ 0 p).le) _ _ hP.1 hQ.1
  have hl := pair_weight_laws hρ
  have he : coefficients f - coefficients g =
      convolution (firstAxis (derivativeCoefficients f))
        (WienerReciprocalSeries.remainder (firstAxis f)-WienerReciprocalSeries.remainder (firstAxis g))+
      convolution (firstAxis (derivativeCoefficients f)-firstAxis (derivativeCoefficients g))
        (WienerReciprocalSeries.remainder (firstAxis g)) :=
    convolution_difference _ hl.1 hl.2.2.1
      (firstAxis (derivativeCoefficients f)) (firstAxis (derivativeCoefficients g))
      (WienerReciprocalSeries.remainder (firstAxis f)) (WienerReciprocalSeries.remainder (firstAxis g))
      hDf.1 hDg.1 hRF.1 hRG.1
  have hdf : pairWienerNorm ρ 0 (firstAxis (derivativeCoefficients f)) ≤ wienerNorm ρ 1 f :=
    hDf.2.trans_le (derivative_weighted 0 hf).2
  have hdd : pairWienerNorm ρ 0 (firstAxis (derivativeCoefficients f)-firstAxis (derivativeCoefficients g)) ≤
      wienerNorm ρ 1 (f - g) := by
    rw [WienerNormalDifference.firstAxis_derivative_sub]
    exact hDd.2.trans_le (derivative_weighted 0 hd1).2
  have hrg : pairWienerNorm ρ 0 (WienerReciprocalSeries.remainder (firstAxis g)) ≤ 2*wienerNorm ρ 0 g := by
    have hh := hRG.2.2.1
    change pairWienerNorm ρ 0 _ ≤ 2*pairWienerNorm ρ 0 _ at hh
    rwa [hG0.2] at hh
  have hN (k : ℕ) (F : ℤ→ℂ) : 0 ≤ wienerNorm ρ k F :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _))
  have hPN (F : ℤ×ℤ→ℂ) : 0 ≤ pairWienerNorm ρ 0 F :=
    tsum_nonneg (fun p => mul_nonneg (pairWeight_pos ρ 0 p).le (norm_nonneg _))
  have hb : pairWienerNorm ρ 0 (coefficients f - coefficients g) ≤
      wienerNorm ρ 1 f*(4*wienerNorm ρ 0 (f - g))+wienerNorm ρ 1 (f - g)*(2*wienerNorm ρ 0 g) := by
    rw [he]
    have hh : pairWienerNorm ρ 0 (convolution _ _+convolution _ _) ≤
      pairWienerNorm ρ 0 (convolution _ _)+pairWienerNorm ρ 0 (convolution _ _) := hsum.2
    exact (hh.trans (add_le_add hP.2 hQ.2)).trans
      (add_le_add (mul_le_mul hdf hRd.1 (hPN _) (hN 1 f))
        (mul_le_mul hdd hrg (hPN _) (hN 1 (f - g))))
  refine ⟨?_,hb.trans ?_⟩
  · rw [he]
    exact hsum.1
  · nlinarith only [mul_le_mul_of_nonneg_left hd0.2 (hN 1 f),
      mul_le_mul_of_nonneg_left hg0.2 (hN 1 (f - g)),mul_nonneg (hN 1 g) (hN 1 (f - g))]

theorem zero_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 1 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun m => weight ρ 0 m * ‖(NormalQuotientCoefficients.remainder f - NormalQuotientCoefficients.remainder g) m‖) ∧
      wienerNorm ρ 0 (NormalQuotientCoefficients.remainder f - NormalQuotientCoefficients.remainder g) ≤
        4 * (wienerNorm ρ 1 f+wienerNorm ρ 1 g) * wienerNorm ρ 1 (f - g) := by
  have h := pair_zero_difference hρ hf hg hfs hgs
  have hR := TwoAngleRestriction.coefficients_weighted_bound hρ 0 h.1
  have hpair (F : ℤ→ℂ) (hF : Summable (fun m => weight ρ 1 m * ‖F m‖))
      (hs : wienerNorm ρ 1 F ≤ 1/2) : Summable (fun p => ‖coefficients F p‖) := by
    have hf0 := summable_lower (k := 0) hF
    have hF1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hF
    have hF0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hf0.1
    have hRF := reciprocal_pair_bounds hρ hF1.1 (hF0.2.trans_le (hf0.2.trans hs))
    have hDF := TwoAngleVelocityRow.firstAxis_weighted ρ 0 (derivative_weighted 0 hF).1
    exact TwoAngleFourierReconstruction.summable_of_weighted hρ 0
      (pair_zero_convolution hρ _ _ hDF.1 hRF.1).1
  rw [TwoAngleRestriction.coefficients_sub (hpair f hf hfs) (hpair g hg hgs)] at hR
  exact ⟨hR.1,hR.2.trans h.2⟩

theorem full_zero_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 1 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun m => weight ρ 0 m * ‖(NormalQuotientCoefficients.full f - NormalQuotientCoefficients.full g) m‖) ∧
      wienerNorm ρ 0 (NormalQuotientCoefficients.full f - NormalQuotientCoefficients.full g) ≤
        (1+4*(wienerNorm ρ 1 f+wienerNorm ρ 1 g))*wienerNorm ρ 1 (f - g) ∧
      wienerNorm ρ 0 (NormalQuotientCoefficients.full f - NormalQuotientCoefficients.full g) ≤ 5*wienerNorm ρ 1 (f - g) := by
  have hq := zero_difference hρ hf hg hfs hgs
  have hd := derivative_weighted 0 (weighted_sub _ (fun m => (weight_pos ρ 1 m).le) f g hf hg)
  have he : NormalQuotientCoefficients.full f - NormalQuotientCoefficients.full g =
      derivativeCoefficients (f - g)+(NormalQuotientCoefficients.remainder f - NormalQuotientCoefficients.remainder g) := by
    rw [NormalQuotientCoefficients.full,NormalQuotientCoefficients.full,← WienerNormalDifference.derivative_sub]
    abel
  have h := weighted_add (weight ρ 0) (fun m => (weight_pos ρ 0 m).le) _ _ hd.1 hq.1
  rw [he]
  have hb : wienerNorm ρ 0 (derivativeCoefficients (f - g)+(NormalQuotientCoefficients.remainder f - NormalQuotientCoefficients.remainder g)) ≤
      (1+4*(wienerNorm ρ 1 f+wienerNorm ρ 1 g))*wienerNorm ρ 1 (f - g) :=
    (h.2.trans (add_le_add hd.2 hq.2)).trans_eq (by ring)
  refine ⟨h.1,hb,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hfs,hgs])
    (tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _)))

end EulerLean.Patch.NormalQuotientZeroDifference
