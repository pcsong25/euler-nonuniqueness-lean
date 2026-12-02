import EulerLean.Patch.TwoAngleFourierReconstruction
import EulerLean.Patch.WienerLogDifference
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The actual two-angle coefficient remainder is the complex logarithm

Source PDF pages83–84. Evaluation of genuine weighted coefficients is an
actual bounded linear functional. Genuine complete-space summability of
the logarithmic series precedes evaluation. Actual convolution powers
reconstruct as pointwise powers, and the primary complex Taylor theorem
identifies their sum with log(1+F)-F on the proved small norm ball.

No pointwise logarithm identity is an input and no contour equation or
evolution is inferred. Branches are fixed by the actual norm bound<1.
-/

noncomputable section
namespace EulerLean.Patch.WienerLogEvaluation

open WeightedWienerSpace WeightedWienerAlgebra WienerLogSeries WienerLogDifference
open TwoAngleFourierReconstruction WienerConvolution
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem norm_evaluate_le (w : ℤ × ℤ → ℝ) (hw : ∀ p, 1 ≤ w p)
    (g : Space (ℤ × ℤ)) (x : 𝕋 × 𝕋) :
    ‖reconstruct (coefficients w g) x‖ ≤ ‖g‖ := by
  have hp (p) : 0 < w p := zero_lt_one.trans_le (hw p)
  have hs := WeightedWienerLaws.summable_norm_coefficients w hw g
  rw [norm_eq_weighted_sum hp]
  exact (norm_apply_le hs x).trans (Summable.tsum_le_tsum
    (fun p => le_mul_of_one_le_left (norm_nonneg _) (hw p)) hs (summable_coefficients hp g))

def evaluationLinear (w : ℤ × ℤ → ℝ) (hw : ∀ p, 1 ≤ w p) (x : 𝕋 × 𝕋) :
    Space (ℤ × ℤ) →ₗ[ℂ] ℂ where
  toFun g := reconstruct (coefficients w g) x
  map_add' f g := by
    rw [coefficients_add, reconstruct_add
      (WeightedWienerLaws.summable_norm_coefficients w hw f)
      (WeightedWienerLaws.summable_norm_coefficients w hw g)]
    rfl
  map_smul' c g := by
    rw [coefficients_smul, reconstruct_smul (WeightedWienerLaws.summable_norm_coefficients w hw g)]
    rfl

def evaluation (w : ℤ × ℤ → ℝ) (hw : ∀ p, 1 ≤ w p) (x : 𝕋 × 𝕋) :
    Space (ℤ × ℤ) →L[ℂ] ℂ :=
  (evaluationLinear w hw x).mkContinuous 1 (fun g => by
    change ‖reconstruct (coefficients w g) x‖ ≤ 1 * ‖g‖
    simpa only [one_mul] using norm_evaluate_le w hw g x)

theorem evaluation_apply (w : ℤ × ℤ → ℝ) (hw : ∀ p, 1 ≤ w p)
    (x : 𝕋 × 𝕋) (g : Space (ℤ × ℤ)) :
    evaluation w hw x g = reconstruct (coefficients w g) x := rfl

theorem summable_norm_power {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (n : ℕ) :
    Summable (fun p => ‖coefficientPower f n p‖) := by
  classical
  induction n with
  | zero =>
      apply summable_of_ne_finset_zero (s := {0})
      intro p hp
      simp only [Finset.mem_singleton] at hp
      simp [coefficientPower, hp]
  | succ n ih => exact (summable_norm_convolution hf ih).1

theorem reconstruct_power {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (n : ℕ) :
    reconstruct (coefficientPower f n) = reconstruct f ^ n := by
  classical
  induction n with
  | zero =>
      have he : coefficientPower f 0 = Pi.single (0 : ℤ × ℤ) (1 : ℂ) := by
        funext p
        simp only [coefficientPower, Set.indicator, Set.mem_singleton_iff, Pi.single_apply]
      rw [he, reconstruct_unit, pow_zero]
  | succ n ih =>
      change reconstruct (convolution f (coefficientPower f n)) = _
      rw [reconstruct_convolution hf (summable_norm_power hf n), ih, pow_succ']

theorem scalar_log_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => logScalar n * z ^ (n + 2)) (Complex.log (1 + z) - z) := by
  have hh := Complex.hasSum_taylorSeries_log hz
  have hsum : (∑ i ∈ Finset.range 2, (-1 : ℂ) ^ (i + 1) * z ^ i / i) = z := by
    norm_num [Finset.sum_range_succ]
  have ht : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 2 + 1) * z ^ (n + 2) / ((n + 2 : ℕ) : ℂ))
      (Complex.log (1 + z) - z) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => (-1 : ℂ) ^ (n + 1) * z ^ n / n) 2).mpr
    rw [hsum, sub_add_cancel]
    exact hh
  convert! ht using 1
  funext n
  dsimp only [logScalar]
  push_cast
  ring

theorem reconstruct_log_remainder (w v : ℤ × ℤ → ℝ)
    (hw : ∀ p, 1 ≤ w p) (hdom : ∀ p, w p ≤ v p)
    (hwprod : ∀ p q, w (p + q) ≤ w p * w q)
    (hvprod : ∀ p q, v (p + q) ≤ v p * w q + w p * v q)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun p => v p * ‖f p‖))
    (hsmall : coefficientNorm w f ≤ 1 / 2) (x : 𝕋 × 𝕋) :
    reconstruct (logRemainder f) x = Complex.log (1 + reconstruct f x) - reconstruct f x := by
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
    have hh' : ‖reconstruct f x‖ ≤ coefficientNorm w f := (norm_apply_le hs x).trans hh
    exact (hh'.trans hsmall).trans_lt (by norm_num)
  let A : ℕ → Space (ℤ × ℤ) := fun n => ofCoefficients hp (logTerm f n)
    (log_term_bounds w v hw hdom hwprod hvprod f hf hsmall n).2.1
  have hA : Summable A := summable_log_series w v hw hdom hwprod hvprod f hf hsmall
  have hcoef : coefficients v (∑' n, A n) = logRemainder f := by
    funext p
    change coefficientCLM v p (∑' n, A n) = ∑' n, logTerm f n p
    rw [(coefficientCLM v p).map_tsum hA]
    apply tsum_congr
    intro n
    simp only [coefficientCLM_apply, A, coefficients_ofCoefficients]
  have he (n : ℕ) : evaluation v hv x (A n) = logScalar n * (reconstruct f x) ^ (n + 2) := by
    rw [evaluation_apply]
    dsimp only [A]
    rw [coefficients_ofCoefficients]
    change reconstruct ((logScalar n) • coefficientPower f (n + 2)) x = _
    rw [reconstruct_smul (summable_norm_power hs (n + 2)), reconstruct_power hs (n + 2)]
    simp only [ContinuousMap.smul_apply, ContinuousMap.pow_apply, smul_eq_mul]
  have hh := (evaluation v hv x).hasSum hA.hasSum
  rw [show (fun n => evaluation v hv x (A n)) =
    (fun n => logScalar n * (reconstruct f x) ^ (n + 2)) from funext he,
    evaluation_apply, hcoef] at hh
  exact hh.unique (scalar_log_hasSum hn)

theorem pair_log_identity {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℤ × ℤ → ℂ)
    (hf : Summable (fun p => pairWeight ρ 1 p * ‖f p‖))
    (hsmall : pairWienerNorm ρ 0 f ≤ 1 / 2) (x : 𝕋 × 𝕋) :
    reconstruct (logRemainder f) x = Complex.log (1 + reconstruct f x) - reconstruct f x := by
  have h := pair_weight_laws hρ
  have hdom (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    simp only [pairWeight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  exact reconstruct_log_remainder _ _ h.1 hdom h.2.2.1 h.2.2.2 f hf hsmall x

end EulerLean.Patch.WienerLogEvaluation
