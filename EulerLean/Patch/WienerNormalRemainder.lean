import EulerLean.Patch.WienerReciprocalEvaluation
import EulerLean.Patch.TwoAngleVelocityRow
import EulerLean.Patch.CircularLogSeriesVelocity
import Mathlib.Tactic

/-!
# The actual nonlinear radial-normal quotient in Wiener norms

Source (7.13), PDF page82, and the geometric series estimate on page84.
The actual coefficient array reconstructs r_theta/(1+r)-r_theta at every
pair of real angles. Genuine coefficient, reciprocal and convolution
summability precedes reconstruction, division and the norm estimates.
The input needs only E0<=1/2; no smallness condition is imposed on E1 or E2.
Its actual zero-order norm is <=2 E0 E1 and first-order norm <=6 E1 E2.
The angular derivative is the actual derivative of the reconstructed graph,
not an independently supplied tangent. This closes one quadratic normal
factor; a difference bound and the full contour/PDE remainder remain open.
-/

noncomputable section
namespace EulerLean.Patch.WienerNormalRemainder
open CircularMultiplier FourierAngularDerivative WienerConvolution
open WienerDividedDifferenceFunctions WienerLogSeries
local notation "𝕋" => AddCircle (2 * Real.pi)

def coefficients (f : ℤ → ℂ) : ℤ × ℤ → ℂ :=
  convolution (firstAxis (derivativeCoefficients f)) (WienerReciprocalSeries.remainder (firstAxis f))

theorem order_step (ρ : ℝ) (k : ℕ) (m : ℤ) : weight ρ k m ≤ weight ρ (k + 1) m := by
  unfold weight
  rw [pow_succ]
  have hx : 0 ≤ (1 + |(m : ℝ)|) ^ k := by positivity
  nlinarith only [mul_nonneg hx (abs_nonneg (m : ℝ)), Real.exp_pos (ρ * |(m : ℝ)|)]

theorem summable_lower {ρ : ℝ} {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k + 1) m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖f m‖) ∧ wienerNorm ρ k f ≤ wienerNorm ρ (k + 1) f := by
  have hb (m : ℤ) : weight ρ k m * ‖f m‖ ≤ weight ρ (k + 1) m * ‖f m‖ :=
    mul_le_mul_of_nonneg_right (order_step ρ k m) (norm_nonneg _)
  have hs := hf.of_nonneg_of_le (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)) hb
  exact ⟨hs, Summable.tsum_le_tsum hb hs hf⟩

theorem derivative_weighted {ρ : ℝ} (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k + 1) m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖derivativeCoefficients f m‖) ∧
      wienerNorm ρ k (derivativeCoefficients f) ≤ wienerNorm ρ (k + 1) f := by
  have hb (m : ℤ) : weight ρ k m * ‖derivativeCoefficients f m‖ ≤
      weight ρ (k + 1) m * ‖f m‖ := by
    rw [norm_derivativeCoefficients]
    unfold weight
    rw [pow_succ]
    have he : 0 ≤ (1 + |(m : ℝ)|) ^ k * Real.exp (ρ * |(m : ℝ)|) * ‖f m‖ := by positivity
    nlinarith only [he]
  have hs := hf.of_nonneg_of_le (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)) hb
  exact ⟨hs, Summable.tsum_le_tsum hb hs hf⟩

theorem reciprocal_pair_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ 1 p * ‖F p‖))
    (hsmall : pairWienerNorm ρ 0 F ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖WienerReciprocalSeries.remainder F p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖WienerReciprocalSeries.remainder F p‖) ∧
      pairWienerNorm ρ 0 (WienerReciprocalSeries.remainder F) ≤ 2 * pairWienerNorm ρ 0 F ∧
      pairWienerNorm ρ 1 (WienerReciprocalSeries.remainder F) ≤ 4 * pairWienerNorm ρ 1 F := by
  have hl := pair_weight_laws hρ
  have hdom (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    unfold pairWeight
    simp only [pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  have hR := WienerReciprocalSeries.summable_and_bounds _ _ hl.1 hdom hl.2.2.1 hl.2.2.2 F hF hsmall
  exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩

theorem weighted_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 0 f ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖coefficients f p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖coefficients f p‖) ∧
      pairWienerNorm ρ 0 (coefficients f) ≤ 2 * wienerNorm ρ 0 f * wienerNorm ρ 1 f ∧
      pairWienerNorm ρ 1 (coefficients f) ≤ 6 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hf0 := (summable_lower (k := 0) hf1).1
  have hF1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hf1
  have hF0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hf0
  have hD1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 (derivative_weighted 1 hf).1
  have hD0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 (derivative_weighted 0 hf1).1
  have hsmall' : pairWienerNorm ρ 0 (firstAxis f) ≤ 1 / 2 := by
    rw [hF0.2]; exact hsmall
  have hR := reciprocal_pair_bounds hρ hF1.1 hsmall'
  have hR0 : pairWienerNorm ρ 0 (WienerReciprocalSeries.remainder (firstAxis f)) ≤
      2 * wienerNorm ρ 0 f := by
    have hh := hR.2.2.1
    change pairWienerNorm ρ 0 _ ≤ 2 * pairWienerNorm ρ 0 _ at hh
    simpa only [hF0.2] using hh
  have hR1 : pairWienerNorm ρ 1 (WienerReciprocalSeries.remainder (firstAxis f)) ≤
      4 * wienerNorm ρ 1 f := by
    have hh := hR.2.2.2
    change pairWienerNorm ρ 1 _ ≤ 4 * pairWienerNorm ρ 1 _ at hh
    simpa only [hF1.2] using hh
  have hprod0 := pair_zero_convolution hρ _ _ hD0.1 hR.1
  have hprod1 := pair_one_convolution hρ _ _ hD1.1 hR.2.1
  have hD0b : pairWienerNorm ρ 0 (firstAxis (derivativeCoefficients f)) ≤ wienerNorm ρ 1 f :=
    hD0.2.trans_le (derivative_weighted 0 hf1).2
  have hD1b : pairWienerNorm ρ 1 (firstAxis (derivativeCoefficients f)) ≤ wienerNorm ρ 2 f :=
    hD1.2.trans_le (derivative_weighted 1 hf).2
  have hE1 : 0 ≤ wienerNorm ρ 1 f := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ _ m).le (norm_nonneg _))
  have hE2 : 0 ≤ wienerNorm ρ 2 f := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ _ m).le (norm_nonneg _))
  have hE01 := (summable_lower (k := 0) hf1).2
  have hE12 := (summable_lower (k := 1) hf).2
  refine ⟨hprod0.1, hprod1.1, ?_, ?_⟩
  · calc
      _ ≤ pairWienerNorm ρ 0 (firstAxis (derivativeCoefficients f)) *
          pairWienerNorm ρ 0 (WienerReciprocalSeries.remainder (firstAxis f)) := hprod0.2
      _ ≤ wienerNorm ρ 1 f * (2 * wienerNorm ρ 0 f) := mul_le_mul hD0b hR0 (tsum_nonneg (fun p => mul_nonneg (pairWeight_pos ρ _ p).le (norm_nonneg _))) hE1
      _ = _ := by ring
  · calc
      _ ≤ pairWienerNorm ρ 1 (firstAxis (derivativeCoefficients f)) *
          pairWienerNorm ρ 0 (WienerReciprocalSeries.remainder (firstAxis f)) +
          pairWienerNorm ρ 0 (firstAxis (derivativeCoefficients f)) *
            pairWienerNorm ρ 1 (WienerReciprocalSeries.remainder (firstAxis f)) := hprod1.2
      _ ≤ wienerNorm ρ 2 f * (2 * wienerNorm ρ 0 f) + wienerNorm ρ 1 f * (4 * wienerNorm ρ 1 f) := add_le_add
        (mul_le_mul hD1b hR0 (tsum_nonneg (fun p => mul_nonneg (pairWeight_pos ρ _ p).le (norm_nonneg _))) hE2)
        (mul_le_mul hD0b hR1 (tsum_nonneg (fun p => mul_nonneg (pairWeight_pos ρ _ p).le (norm_nonneg _))) hE1)
      _ ≤ 6 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by nlinarith only [mul_le_mul_of_nonneg_left hE01 hE2, mul_le_mul_of_nonneg_left hE12 hE1]

theorem actual_normal_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hsmall : wienerNorm ρ 0 f ≤ 1 / 2) (θ β : ℝ) :
    1 + angular f θ ≠ 0 ∧
      TwoAngleFourierReconstruction.reconstruct (coefficients f)
        ((θ : 𝕋), (β : 𝕋)) = deriv (angular f) θ / (1 + angular f θ) - deriv (angular f) θ := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hf0 := (summable_lower (k := 0) hf1).1
  have hfc := CircularLogSeriesVelocity.summability_of_weighted hρ hf1
  have hF1 := TwoAngleVelocityRow.firstAxis_weighted ρ 1 hf1
  have hF0 := TwoAngleVelocityRow.firstAxis_weighted ρ 0 hf0
  have hsmall' : pairWienerNorm ρ 0 (firstAxis f) ≤ 1 / 2 := by rw [hF0.2]; exact hsmall
  have hR := reciprocal_pair_bounds hρ hF1.1 hsmall'
  have hd := (derivative_weighted 0 hf1).1
  have hd0 := (TwoAngleVelocityRow.firstAxis_weighted ρ 0 hd).1
  have hs := WienerReciprocalEvaluation.pair_inverse_identity hρ (firstAxis f) hF1.1 hsmall'
    ((θ : 𝕋), (β : 𝕋))
  rw [reconstruct_firstAxis hfc.1] at hs
  change 1 + angular f θ ≠ 0 ∧ _ at hs
  refine ⟨hs.1, ?_⟩
  rw [coefficients, TwoAngleFourierReconstruction.convolution_apply
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hd0)
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hR.1),
    reconstruct_firstAxis (summable_derivativeCoefficients hfc.2)]
  change angular (derivativeCoefficients f) θ * _ = _
  rw [← (hasDerivAt_angular hfc.1 hfc.2 θ).deriv]
  dsimp only [angular, Prod.fst] at hs ⊢
  field_simp [hs.1]
  linear_combination (deriv (angular f) θ) * hs.2

end EulerLean.Patch.WienerNormalRemainder
