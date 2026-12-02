/-
The one-angle weighted coefficient evaluation is a genuine bounded complex
linear functional. Actual absolute summability precedes character-series
evaluation and reconstruction of every convolution power.
-/
import EulerLean.Patch.WienerRadialProjection

noncomputable section
namespace EulerLean.Patch.WienerAngularEvaluation
open WeightedWienerSpace WeightedWienerAlgebra WeightedWienerLaws FourierReconstruction WienerConvolution WienerLogSeries
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem norm_evaluate_le (w : ℤ → ℝ) (hw : ∀ m, 1 ≤ w m) (g : Space ℤ) (θ : 𝕋) :
    ‖reconstruct (WeightedWienerSpace.coefficients w g) θ‖ ≤ ‖g‖ := by
  have hp (m) : 0 < w m := zero_lt_one.trans_le (hw m)
  have hs := summable_norm_coefficients w hw g
  rw [norm_eq_weighted_sum hp]
  exact (norm_apply_le hs θ).trans (Summable.tsum_le_tsum
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (hw m)) hs (summable_coefficients hp g))

def evaluationLinear (w : ℤ → ℝ) (hw : ∀ m, 1 ≤ w m) (θ : 𝕋) : Space ℤ →ₗ[ℂ] ℂ where
  toFun g := reconstruct (WeightedWienerSpace.coefficients w g) θ
  map_add' f g := by
    rw [coefficients_add, reconstruct_add (summable_norm_coefficients w hw f)
      (summable_norm_coefficients w hw g)]
    rfl
  map_smul' c g := by
    rw [coefficients_smul, reconstruct_smul (summable_norm_coefficients w hw g)]
    rfl

def evaluation (w : ℤ → ℝ) (hw : ∀ m, 1 ≤ w m) (θ : 𝕋) : Space ℤ →L[ℂ] ℂ :=
  (evaluationLinear w hw θ).mkContinuous 1 (fun g => by
    change ‖reconstruct (WeightedWienerSpace.coefficients w g) θ‖ ≤ 1 * ‖g‖
    simpa only [one_mul] using norm_evaluate_le w hw g θ)

theorem evaluation_apply (w : ℤ → ℝ) (hw : ∀ m, 1 ≤ w m) (θ : 𝕋) (g : Space ℤ) :
    evaluation w hw θ g = reconstruct (WeightedWienerSpace.coefficients w g) θ := rfl

theorem summable_norm_power {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (n : ℕ) :
    Summable (fun m => ‖coefficientPower f n m‖) := by
  classical
  induction n with
  | zero =>
    apply summable_of_ne_finset_zero (s := {0})
    intro m hm
    simp only [Finset.mem_singleton] at hm
    simp [coefficientPower, hm]
  | succ n ih => exact (FourierReconstructionProduct.summable_norm_convolution hf ih).1

theorem reconstruct_power {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (n : ℕ) :
    reconstruct (coefficientPower f n) = reconstruct f ^ n := by
  classical
  induction n with
  | zero =>
    have he : coefficientPower f 0 = Pi.single (0 : ℤ) (1 : ℂ) := by
      funext m
      simp only [coefficientPower, Set.indicator, Set.mem_singleton_iff, Pi.single_apply]
    rw [he, WienerRadialProjection.reconstruct_single, one_smul, pow_zero]
    ext θ
    exact fourier_zero
  | succ n ih =>
    change reconstruct (convolution f (coefficientPower f n)) = _
    rw [FourierReconstructionProduct.reconstruct_convolution hf (summable_norm_power hf n), ih, pow_succ']

end EulerLean.Patch.WienerAngularEvaluation
