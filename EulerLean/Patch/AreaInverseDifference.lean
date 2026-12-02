/-
Actual tame differences of the SAME source PDF84 Wiener area inverse.
The proved area equation gives a literal quadratic resolvent identity.
Genuine weighted sums and mixed-order product subtraction precede the
absorption using ONLY first-order smallness. No difference estimate or
higher-order smallness is assumed.
-/
import EulerLean.Patch.AreaInverseEvaluation

noncomputable section
namespace EulerLean.Patch.AreaInverseDifference
open CircularMultiplier WienerConvolution WienerLogDifference WienerNormalRemainder
open AreaInverseSeries AreaInverseEvaluation RadialNormalRemainder

theorem coefficient_identity {ρ : ℝ} (hρ : 0 ≤ ρ) {H G : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖))
    (hG : Summable (fun m => weight ρ 2 m * ‖G m‖))
    (hsH : wienerNorm ρ 1 H ≤ 1/8) (hsG : wienerNorm ρ 1 G ≤ 1/8) :
    candidate H - candidate G = (H-G) - (1/2 : ℂ) •
      (convolution (candidate H) (candidate H) - convolution (candidate G) (candidate G)) := by
  have he : H-G = AreaLinearCommutator.area (candidate H) - AreaLinearCommutator.area (candidate G) := by
    rw [area_candidate hρ hH hsH, area_candidate hρ hG hsG]
  rw [he]
  unfold AreaLinearCommutator.area
  module

theorem tame_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {H G : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖))
    (hG : Summable (fun m => weight ρ 2 m * ‖G m‖))
    (hsH : wienerNorm ρ 1 H ≤ 1/8) (hsG : wienerNorm ρ 1 G ≤ 1/8) :
    Summable (fun m => weight ρ 1 m * ‖(candidate H-candidate G) m‖) ∧
      Summable (fun m => weight ρ 2 m * ‖(candidate H-candidate G) m‖) ∧
      wienerNorm ρ 1 (candidate H-candidate G) ≤ 2*wienerNorm ρ 1 (H-G) ∧
      wienerNorm ρ 2 (candidate H-candidate G) ≤ 2*wienerNorm ρ 2 (H-G) +
        4*(wienerNorm ρ 2 H+wienerNorm ρ 2 G)*wienerNorm ρ 1 (H-G) := by
  have hR := candidate_bounds hρ hH hsH
  have hS := candidate_bounds hρ hG hsG
  have hD1 := weighted_sub (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hR.1 hS.1
  have hD2 := weighted_sub (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) _ _ hR.2.1 hS.2.1
  have hInput2 := weighted_sub (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) _ _ hH hG
  have hInput1 := (summable_lower (k := 1) hInput2).1
  have hP := product_difference_bounds (weight ρ 1) (weight ρ 2)
    (WienerProjections.one_le_weight hρ 1) (order_step ρ 1)
    (WienerProjections.weight_submultiplicative hρ 1) (WienerOrderTwoProduct.weight_product hρ)
    (candidate H) (candidate G) (candidate H) (candidate G)
    hR.1 hR.2.1 hS.1 hS.2.1 hR.1 hR.2.1 hS.1 hS.2.1
  have hC1 := weighted_smul ρ 1 (1/2 : ℂ) hP.1
  have hC2 := weighted_smul ρ 2 (1/2 : ℂ) hP.2.1
  have hB1 := weighted_sub_bound ρ 1 hInput1 hC1.1
  have hB2 := weighted_sub_bound ρ 2 hInput2 hC2.1
  have he := coefficient_identity hρ hH hG hsH hsG
  have hn := RegularLogRemainderDifference.wienerNorm_nonneg
  have hc : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  have hb1 : wienerNorm ρ 1 (candidate H-candidate G) ≤ wienerNorm ρ 1 (H-G) +
      (1/2 : ℝ)*wienerNorm ρ 1 (convolution (candidate H) (candidate H)-convolution (candidate G) (candidate G)) := by
    rw [he]
    exact hB1.2.trans_eq (by rw [hC1.2,hc])
  have hb2 : wienerNorm ρ 2 (candidate H-candidate G) ≤ wienerNorm ρ 2 (H-G) +
      (1/2 : ℝ)*wienerNorm ρ 2 (convolution (candidate H) (candidate H)-convolution (candidate G) (candidate G)) := by
    rw [he]
    exact hB2.2.trans_eq (by rw [hC2.2,hc])
  have hp1 : wienerNorm ρ 1 (convolution (candidate H) (candidate H)-convolution (candidate G) (candidate G)) ≤
      (wienerNorm ρ 1 (candidate H)+wienerNorm ρ 1 (candidate G))*wienerNorm ρ 1 (candidate H-candidate G) :=
    hP.2.2.1.trans_eq (by simp only [WienerLogSeries.coefficientNorm, wienerNorm]; ring)
  have hp2 : wienerNorm ρ 2 (convolution (candidate H) (candidate H)-convolution (candidate G) (candidate G)) ≤
      (wienerNorm ρ 2 (candidate H)+wienerNorm ρ 2 (candidate G))*wienerNorm ρ 1 (candidate H-candidate G) +
      (wienerNorm ρ 1 (candidate H)+wienerNorm ρ 1 (candidate G))*wienerNorm ρ 2 (candidate H-candidate G) :=
    hP.2.2.2.trans_eq (by simp only [WienerLogSeries.coefficientNorm, wienerNorm]; ring)
  have hSmall : wienerNorm ρ 1 (candidate H)+wienerNorm ρ 1 (candidate G) ≤ 1/2 := by
    linarith only [hR.2.2.1,hS.2.2.1,hsH,hsG]
  have hSmallD1 := mul_le_mul_of_nonneg_right hSmall (hn ρ 1 (candidate H-candidate G))
  have hSmallD2 := mul_le_mul_of_nonneg_right hSmall (hn ρ 2 (candidate H-candidate G))
  have hFirst : wienerNorm ρ 1 (candidate H-candidate G) ≤ 2*wienerNorm ρ 1 (H-G) := by
    nlinarith only [hb1,hp1,hSmallD1,hn ρ 1 (H-G)]
  have hSum2 : wienerNorm ρ 2 (candidate H)+wienerNorm ρ 2 (candidate G) ≤
      3*(wienerNorm ρ 2 H+wienerNorm ρ 2 G) := by linarith only [hR.2.2.2,hS.2.2.2]
  have hHigher := mul_le_mul hSum2 hFirst (hn ρ 1 (candidate H-candidate G))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (add_nonneg (hn ρ 2 H) (hn ρ 2 G)))
  refine ⟨hD1,hD2,hFirst,?_⟩
  nlinarith only [hb2,hp2,hSmallD2,hHigher,hn ρ 2 (H-G)]

end EulerLean.Patch.AreaInverseDifference
