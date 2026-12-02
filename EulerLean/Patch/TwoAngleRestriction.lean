import EulerLean.Patch.TwoAngleFourierReconstruction
import EulerLean.Patch.WienerDividedDifferenceFunctions
import Mathlib.Tactic

/-!
# Actual beta-zero restriction and summed Fourier coefficients

Source PDF pp.82--84: theta-only normal factors are genuine one-angle
functions. This is evaluation at beta=0, rather than integration selecting
a single beta frequency. The output coefficient at m is the ACTUAL sum of
all input beta frequencies F(m,n).

The source weight at m is at most the pair weight at (m,n), at EVERY
natural order and nonnegative analytic radius. Genuine absolute weighted
double summability gives absolute row sums and output weighted summability
BEFORE the norm bound. Genuine unweighted double summability precedes the
row/frequency interchange proving equality of the actual continuous
reconstructions. No Fourier injectivity or beta-support assumption is used.

Actual subtraction and recovery of the Fourier coefficients of the literal
restricted function are included. No contour equation is claimed.
-/

noncomputable section
namespace EulerLean.Patch.TwoAngleRestriction
open Set Filter MeasureTheory Complex CircularMultiplier WienerConvolution
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def coefficients (F : ℤ × ℤ → ℂ) (m : ℤ) : ℂ := ∑' n : ℤ, F (m,n)

def restriction (F : C(𝕋 × 𝕋, ℂ)) : C(𝕋, ℂ) where
  toFun θ := F (θ,0)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)

theorem summable_norm_rows {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) (m : ℤ) :
    Summable (fun n => ‖F (m,n)‖) := hF.prod_factor m

theorem summable_norm_coefficients {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) :
    Summable (fun m => ‖coefficients F m‖) :=
  hF.prod.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => norm_tsum_le_tsum_norm (summable_norm_rows hF m))

theorem weight_le_pair {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (m n : ℤ) :
    weight ρ k m ≤ pairWeight ρ k (m,n) := by
  unfold weight pairWeight
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (by linarith only [abs_nonneg (n:ℝ)]) k)
    (Real.exp_le_exp.mpr (by nlinarith only [hρ,abs_nonneg (n:ℝ)]))
    (Real.exp_pos _).le (by positivity)

theorem coefficients_weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {F : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ k p * ‖F p‖)) :
    Summable (fun m => weight ρ k m * ‖coefficients F m‖) ∧
      wienerNorm ρ k (coefficients F) ≤ pairWienerNorm ρ k F := by
  have h0 := TwoAngleFourierReconstruction.summable_of_weighted hρ k hF
  have hpoint (p : ℤ × ℤ) : weight ρ k p.1 * ‖F p‖ ≤ pairWeight ρ k p * ‖F p‖ :=
    mul_le_mul_of_nonneg_right (weight_le_pair hρ k p.1 p.2) (norm_nonneg _)
  have hw := hF.of_nonneg_of_le
    (fun p => mul_nonneg (weight_pos ρ k p.1).le (norm_nonneg _)) hpoint
  have hb (m : ℤ) : weight ρ k m * ‖coefficients F m‖ ≤ ∑' n : ℤ, weight ρ k m * ‖F (m,n)‖ := by
    calc
      _ ≤ weight ρ k m * (∑' n : ℤ, ‖F (m,n)‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (summable_norm_rows h0 m)) (weight_pos ρ k m).le
      _ = _ := (summable_norm_rows h0 m).tsum_mul_left _ |>.symm
  have hs := hw.prod.of_nonneg_of_le
    (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)) hb
  refine ⟨hs, ?_⟩
  exact (Summable.tsum_le_tsum hb hs hw.prod).trans
    ((hw.tsum_prod.symm.le).trans (Summable.tsum_le_tsum hpoint hw hF))

theorem reconstruct_coefficients {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) :
    FourierReconstruction.reconstruct (coefficients F) =
      restriction (TwoAngleFourierReconstruction.reconstruct F) := by
  ext θ
  have hp := (TwoAngleFourierReconstruction.hasSum_apply hF (θ,0)).summable
  change FourierReconstruction.reconstruct (coefficients F) θ =
    TwoAngleFourierReconstruction.reconstruct F (θ,0)
  rw [FourierReconstruction.apply_eq_tsum (summable_norm_coefficients hF),
    TwoAngleFourierReconstruction.apply_eq_tsum hF, hp.tsum_prod]
  apply tsum_congr
  intro m
  simp only [show ∀ n : ℤ, fourier n (0:𝕋) = 1 from fun n => by simp, mul_one]
  exact ((hF.of_norm.prod_factor m).tsum_mul_right (fourier m θ)).symm

theorem reconstruct_apply {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) (θ : 𝕋) :
    FourierReconstruction.reconstruct (coefficients F) θ =
      TwoAngleFourierReconstruction.reconstruct F (θ,0) :=
  congrArg (fun g : C(𝕋,ℂ) => g θ) (reconstruct_coefficients hF)

theorem coefficients_sub {F G : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => ‖F p‖)) (hG : Summable (fun p => ‖G p‖)) :
    coefficients (F-G) = coefficients F-coefficients G := by
  funext m
  exact (hF.of_norm.prod_factor m).tsum_sub (hG.of_norm.prod_factor m)

theorem coefficients_firstAxis (f : ℤ → ℂ) :
    coefficients (WienerDividedDifferenceFunctions.firstAxis f) = f := by
  classical
  funext m
  simp [coefficients,WienerDividedDifferenceFunctions.firstAxis,Pi.single_apply]

theorem fourierCoeff_restriction {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) (m : ℤ) :
    fourierCoeff (restriction (TwoAngleFourierReconstruction.reconstruct F)) m = coefficients F m := by
  rw [← reconstruct_coefficients hF]
  exact FourierReconstruction.fourierCoeff_reconstruct (summable_norm_coefficients hF) m

end EulerLean.Patch.TwoAngleRestriction
