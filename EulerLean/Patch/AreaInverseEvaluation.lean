/-
Actual Wiener inverse of h=r+r²/2, source PDF84. Genuine Banach summation
precedes evaluation of the binomial series as the principal sqrt(1+2h)−1.
Actual coefficient recovery proves area(candidate H)=H and, on the stated
small graph neighborhood, candidate(area r)=r. No inverse identity is assumed.
Only the first-order norm is small; higher-order summability is genuine.
-/
import EulerLean.Patch.AreaInverseSeries
import EulerLean.Patch.AreaInverseScalar
import EulerLean.Patch.WienerAngularEvaluation
import EulerLean.Patch.AreaLinearCommutator

noncomputable section
namespace EulerLean.Patch.AreaInverseEvaluation
open CircularMultiplier WienerLogSeries WienerNormalRemainder FourierReconstruction
open WeightedWienerSpace WienerAngularEvaluation AreaInverseSeries WienerLogDifference
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem norm_reconstruct_lt_half {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) (θ : 𝕋) :
    ‖reconstruct H θ‖ < 1/2 := by
  have hH1 := (summable_lower (k := 1) hH).1
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ hH1).1
  have hb := Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (norm_nonneg _)
    (WienerProjections.one_le_weight hρ 1 m)) hn hH1
  exact ((norm_apply_le hn θ).trans (hb.trans hs)).trans_lt (by norm_num)

theorem reconstruct_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) (θ : 𝕋) :
    reconstruct (AreaInverseSeries.remainder H) θ =
      (1+2*reconstruct H θ) ^ (1/2 : ℂ) - 1 - reconstruct H θ := by
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ (summable_lower (k := 1) hH).1).1
  let A : ℕ → Space ℤ := fun n => ofCoefficients (weight_pos ρ 2) (term H n)
    (term_bounds hρ hH hs n).2.1
  have heNorm (n : ℕ) : ‖A n‖ = wienerNorm ρ 2 (term H n) := by
    rw [norm_eq_weighted_sum (weight_pos ρ 2), coefficients_ofCoefficients]
    rfl
  have hA : Summable A := (summable_term_norms hρ hH hs).2.of_norm_bounded
    (fun n => (heNorm n).le)
  have hcoef : WeightedWienerSpace.coefficients (weight ρ 2) (∑' n, A n) = AreaInverseSeries.remainder H := by
    funext m
    change coefficientCLM (weight ρ 2) m (∑' n, A n) = ∑' n, term H n m
    rw [(coefficientCLM (weight ρ 2) m).map_tsum hA]
    apply tsum_congr
    intro n
    simp only [coefficientCLM_apply, A, coefficients_ofCoefficients]
  have he (n : ℕ) : evaluation (weight ρ 2) (WienerProjections.one_le_weight hρ 2) θ (A n) =
      AreaInverseCoefficients.coefficient (n+2) * (reconstruct H θ)^(n+2) := by
    rw [evaluation_apply]
    dsimp only [A]
    rw [coefficients_ofCoefficients]
    change reconstruct (AreaInverseCoefficients.coefficient (n+2) • coefficientPower H (n+2)) θ = _
    rw [reconstruct_smul (summable_norm_power hn (n+2)), reconstruct_power hn]
    rfl
  have hh := (evaluation (weight ρ 2) (WienerProjections.one_le_weight hρ 2) θ).hasSum hA.hasSum
  rw [show (fun n => evaluation (weight ρ 2) (WienerProjections.one_le_weight hρ 2) θ (A n)) =
      (fun n => AreaInverseCoefficients.coefficient (n+2) * (reconstruct H θ)^(n+2)) from funext he,
    evaluation_apply, hcoef] at hh
  exact hh.unique (AreaInverseScalar.remainder_hasSum (norm_reconstruct_lt_half hρ hH hs θ))

theorem reconstruct_candidate {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) (θ : 𝕋) :
    reconstruct (candidate H) θ = (1+2*reconstruct H θ) ^ (1/2 : ℂ) - 1 := by
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ (summable_lower (k := 1) hH).1).1
  have hr := (CircularLogSeriesVelocity.summability_of_weighted hρ (remainder_bounds hρ hH hs).1).1
  rw [candidate, reconstruct_add hn hr, ContinuousMap.add_apply, reconstruct_remainder hρ hH hs]
  ring

theorem area_candidate {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) :
    AreaLinearCommutator.area (candidate H) = H := by
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ (summable_lower (k := 1) hH).1).1
  have hr := (CircularLogSeriesVelocity.summability_of_weighted hρ (candidate_bounds hρ hH hs).1).1
  have hp := (FourierReconstructionProduct.summable_norm_convolution hr hr).1
  have hh : Summable (fun m => ‖((1/2 : ℂ) • WienerConvolution.convolution (candidate H) (candidate H)) m‖) := by
    simpa only [Pi.smul_apply, norm_smul] using hp.mul_left ‖(1/2 : ℂ)‖
  have ha : Summable (fun m => ‖AreaLinearCommutator.area (candidate H) m‖) :=
    (hr.add hh).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_add_le _ _)
  have he : reconstruct (AreaLinearCommutator.area (candidate H)) = reconstruct H := by
    ext θ
    rw [AreaLinearCommutator.area, reconstruct_add hr hh, reconstruct_smul hp,
      FourierReconstructionProduct.reconstruct_convolution hr hr]
    change reconstruct (candidate H) θ + (1/2 : ℂ) * (reconstruct (candidate H) θ * reconstruct (candidate H) θ) = _
    rw [reconstruct_candidate hρ hH hs θ]
    simpa only [pow_two] using AreaInverseScalar.root_equation (reconstruct H θ)
  funext m
  have hcoef := congrArg (fun f : C(𝕋,ℂ) => fourierCoeff f m) he
  rwa [fourierCoeff_reconstruct ha, fourierCoeff_reconstruct hn] at hcoef


theorem reconstruct_area {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : 𝕋) :
    reconstruct (AreaLinearCommutator.area f) θ = reconstruct f θ + (1/2 : ℂ)*(reconstruct f θ)^2 := by
  have hp := (FourierReconstructionProduct.summable_norm_convolution hf hf).1
  have hh : Summable (fun m => ‖((1/2 : ℂ) • WienerConvolution.convolution f f) m‖) := by
    simpa only [Pi.smul_apply, norm_smul] using hp.mul_left ‖(1/2 : ℂ)‖
  rw [AreaLinearCommutator.area, reconstruct_add hf hh, reconstruct_smul hp,
    FourierReconstructionProduct.reconstruct_convolution hf hf]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, pow_two]

theorem area_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) :
    Summable (fun m => weight ρ 1 m * ‖AreaLinearCommutator.area f m‖) ∧
      Summable (fun m => weight ρ 2 m * ‖AreaLinearCommutator.area f m‖) ∧
      wienerNorm ρ 1 (AreaLinearCommutator.area f) ≤
        wienerNorm ρ 1 f + wienerNorm ρ 0 f*wienerNorm ρ 1 f ∧
      wienerNorm ρ 2 (AreaLinearCommutator.area f) ≤
        wienerNorm ρ 2 f + wienerNorm ρ 1 f*wienerNorm ρ 2 f := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hC1 := WienerConvolution.wiener_one_convolution hρ f f hf1 hf1
  have hC2 := WienerOrderTwoProduct.convolution_bound hρ hf hf
  have hS1 := RadialNormalRemainder.weighted_smul ρ 1 (1/2 : ℂ) hC1.1
  have hS2 := RadialNormalRemainder.weighted_smul ρ 2 (1/2 : ℂ) hC2.1
  have hA1 := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hf1 hS1.1
  have hA2 := weighted_add (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) _ _ hf hS2.1
  have hc : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  have hB1 := mul_le_mul_of_nonneg_left hC1.2 (by norm_num : (0 : ℝ) ≤ 1/2)
  have hB2 := mul_le_mul_of_nonneg_left hC2.2 (by norm_num : (0 : ℝ) ≤ 1/2)
  have hN1 : wienerNorm ρ 1 (AreaLinearCommutator.area f) ≤ wienerNorm ρ 1 f +
      wienerNorm ρ 1 ((1/2 : ℂ) • WienerConvolution.convolution f f) := hA1.2
  have hN2 : wienerNorm ρ 2 (AreaLinearCommutator.area f) ≤ wienerNorm ρ 2 f +
      wienerNorm ρ 2 ((1/2 : ℂ) • WienerConvolution.convolution f f) := hA2.2
  rw [hS1.2,hc] at hN1
  rw [hS2.2,hc] at hN2
  exact ⟨hA1.1,hA2.1,by nlinarith only [hN1,hB1],by nlinarith only [hN2,hB2]⟩

theorem candidate_area {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/16) :
    candidate (AreaLinearCommutator.area f) = f := by
  have hf1 := summable_lower (k := 1) hf
  have hf0 := summable_lower (k := 0) hf1.1
  have hA := area_bounds hρ hf
  have hE := RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 f
  have hsmall : wienerNorm ρ 1 (AreaLinearCommutator.area f) ≤ 1/8 := by
    have hx := mul_le_mul_of_nonneg_right hf0.2 hE
    have hsq := mul_le_mul_of_nonneg_right hs hE
    nlinarith only [hA.2.2.1,hx,hsq,hs]
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1.1).1
  have hr := (CircularLogSeriesVelocity.summability_of_weighted hρ (candidate_bounds hρ hA.2.1 hsmall).1).1
  have he : reconstruct (candidate (AreaLinearCommutator.area f)) = reconstruct f := by
    ext θ
    have hb : ‖reconstruct f θ‖ < 1 := by
      have hnB := Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (norm_nonneg _)
        (WienerProjections.one_le_weight hρ 1 m)) hn hf1.1
      exact ((norm_apply_le hn θ).trans (hnB.trans hs)).trans_lt (by norm_num)
    exact (reconstruct_candidate hρ hA.2.1 hsmall θ).trans
      (AreaInverseScalar.of_small_root hb (reconstruct_area hn θ).symm)
  funext m
  have hcoef := congrArg (fun F : C(𝕋,ℂ) => fourierCoeff F m) he
  rwa [fourierCoeff_reconstruct hr, fourierCoeff_reconstruct hn] at hcoef

end EulerLean.Patch.AreaInverseEvaluation
