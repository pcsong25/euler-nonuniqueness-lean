import EulerLean.Patch.WienerReciprocalSeries
import EulerLean.Patch.WienerLogEvaluation

/-!
# Actual evaluation of the reciprocal coefficient series

Source (7.13), PDF page82. Genuine weighted complete-space summability
precedes evaluation of the geometric convolution series. Actual Fourier
reconstruction of each power and the primary scalar geometric theorem
give remainder=(1+F)^(-1)-1. The norm bound proves 1+F nonzero before the
inverse identity is used. No reciprocal or contour equation is assumed.
-/

noncomputable section
namespace EulerLean.Patch.WienerReciprocalEvaluation

open WeightedWienerSpace WienerLogSeries WienerReciprocalSeries WienerLogEvaluation
open TwoAngleFourierReconstruction WienerConvolution
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem scalar_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * z ^ (n + 1)) ((1 + z)⁻¹ - 1) := by
  have hh := hasSum_geometric_of_norm_lt_one (show ‖-z‖ < 1 by simpa only [norm_neg] using hz)
  have ht : HasSum (fun n : ℕ => (-z) ^ (n + 1)) ((1 + z)⁻¹ - 1) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => (-z) ^ n) 1).mpr
    simpa only [Finset.sum_range_one, pow_zero, sub_add_cancel, sub_neg_eq_add] using hh
  convert! ht using 1
  funext n
  simpa only [neg_one_mul] using (mul_pow (-1 : ℂ) z (n + 1)).symm

theorem reconstruct_remainder (w v : ℤ × ℤ → ℝ)
    (hw : ∀ p, 1 ≤ w p) (hdom : ∀ p, w p ≤ v p)
    (hwprod : ∀ p q, w (p + q) ≤ w p * w q)
    (hvprod : ∀ p q, v (p + q) ≤ v p * w q + w p * v q)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun p => v p * ‖f p‖))
    (hsmall : coefficientNorm w f ≤ 1 / 2) (x : 𝕋 × 𝕋) :
    reconstruct (remainder f) x = (1 + reconstruct f x)⁻¹ - 1 := by
  have hv (p) : 1 ≤ v p := (hw p).trans (hdom p)
  have hp (p) : 0 < v p := zero_lt_one.trans_le (hv p)
  have hs0 : Summable (fun p => w p * ‖f p‖) :=
    hf.of_nonneg_of_le (fun p => mul_nonneg (zero_le_one.trans (hw p)) (norm_nonneg _))
      (fun p => mul_le_mul_of_nonneg_right (hdom p) (norm_nonneg _))
  have hs : Summable (fun p => ‖f p‖) :=
    hf.of_nonneg_of_le (fun p => norm_nonneg _)
      (fun p => le_mul_of_one_le_left (norm_nonneg _) (hv p))
  have hn : ‖reconstruct f x‖ < 1 := by
    have hh := Summable.tsum_le_tsum
      (fun p => le_mul_of_one_le_left (norm_nonneg (f p)) (hw p)) hs hs0
    exact ((norm_apply_le hs x).trans hh |>.trans hsmall).trans_lt (by norm_num)
  have hbounds := term_bounds w v hw hdom hwprod hvprod f hf hsmall
  let A : ℕ → Space (ℤ × ℤ) := fun n => ofCoefficients hp (term f n) (hbounds n).2.1
  have hgeo : Summable (fun n : ℕ => (n + 1 : ℝ) * (1 / 2 : ℝ) ^ n) := by
    have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hn := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
    apply (hn.add hg).congr
    intro n
    ring
  have hnorm : Summable (fun n => ‖A n‖) := by
    apply (hgeo.mul_left (coefficientNorm v f)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [norm_eq_weighted_sum hp, coefficients_ofCoefficients]
    exact (hbounds n).2.2.2
  have hA : Summable A := hnorm.of_norm
  have hcoef : coefficients v (∑' n, A n) = remainder f := by
    funext p
    change coefficientCLM v p (∑' n, A n) = ∑' n, term f n p
    rw [(coefficientCLM v p).map_tsum hA]
    apply tsum_congr
    intro n
    simp only [coefficientCLM_apply, A, coefficients_ofCoefficients]
  have he (n : ℕ) : evaluation v hv x (A n) = (-1 : ℂ) ^ (n + 1) * (reconstruct f x) ^ (n + 1) := by
    rw [evaluation_apply]
    dsimp only [A]
    rw [coefficients_ofCoefficients]
    change reconstruct (((-1 : ℂ) ^ (n + 1)) • coefficientPower f (n + 1)) x = _
    rw [reconstruct_smul (summable_norm_power hs (n + 1)), reconstruct_power hs (n + 1)]
    simp only [ContinuousMap.smul_apply, ContinuousMap.pow_apply, smul_eq_mul]
  have hh := (evaluation v hv x).hasSum hA.hasSum
  rw [show (fun n => evaluation v hv x (A n)) =
    (fun n => (-1 : ℂ) ^ (n + 1) * (reconstruct f x) ^ (n + 1)) from funext he,
    evaluation_apply, hcoef] at hh
  exact hh.unique (scalar_hasSum hn)

theorem pair_inverse_identity {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℤ × ℤ → ℂ)
    (hf : Summable (fun p => pairWeight ρ 1 p * ‖f p‖))
    (hsmall : pairWienerNorm ρ 0 f ≤ 1 / 2) (x : 𝕋 × 𝕋) :
    1 + reconstruct f x ≠ 0 ∧
      (1 + reconstruct f x) * (1 + reconstruct (remainder f) x) = 1 := by
  have h := pair_weight_laws hρ
  have hdom (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    simp only [pairWeight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  have he := reconstruct_remainder _ _ h.1 hdom h.2.2.1 h.2.2.2 f hf hsmall x
  have hzero := (TwoAngleFourierReconstruction.norm_reconstruct_le_pairWienerNorm hρ 0
    (hf.of_nonneg_of_le (fun p => mul_nonneg (pairWeight_pos ρ 0 p).le (norm_nonneg _))
      (fun p => mul_le_mul_of_nonneg_right (hdom p) (norm_nonneg _)))).trans hsmall
  have hn : ‖reconstruct f x‖ < 1 :=
    (((reconstruct f).norm_coe_le_norm x).trans hzero).trans_lt (by norm_num)
  have hne : 1 + reconstruct f x ≠ 0 := by
    intro hz
    have hh : reconstruct f x = -(1 : ℂ) := by linear_combination hz
    rw [hh, norm_neg, norm_one] at hn
    exact (lt_irrefl (1 : ℝ)) hn
  refine ⟨hne, ?_⟩
  rw [he, add_sub_cancel, mul_inv_cancel₀ hne]

end EulerLean.Patch.WienerReciprocalEvaluation
