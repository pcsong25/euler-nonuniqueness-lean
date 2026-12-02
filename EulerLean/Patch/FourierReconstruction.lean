import EulerLean.Patch.CircularLogFourier
import EulerLean.Patch.WienerConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual Fourier reconstruction from absolutely summable coefficients

The reconstructed function is the genuine Banach sum of continuous
characters on the circle of period2*pi. Actual absolute summability
precedes evaluation, norm bounds, integration and recovery of EVERY
Fourier coefficient. Thus coefficient estimates can be connected to
actual functions without a reconstruction assumption.

The coefficient normalization is the probability Haar normalization
used by the manuscript. Nonlinear contour identification is separate.
-/

noncomputable section
namespace EulerLean.Patch.FourierReconstruction

open Set Filter MeasureTheory Complex
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)

def reconstruct (f : ℤ → ℂ) : C(𝕋, ℂ) := ∑' m : ℤ, f m • fourier m

theorem summable_norm_series {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) :
    Summable (fun m : ℤ => ‖f m • (fourier m : C(𝕋, ℂ))‖) := by
  simpa only [norm_smul, fourier_norm, mul_one] using hf

theorem summable_series {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) :
    Summable (fun m : ℤ => f m • (fourier m : C(𝕋, ℂ))) :=
  (summable_norm_series hf).of_norm

theorem hasSum_apply {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (x : 𝕋) :
    HasSum (fun m : ℤ => f m * fourier m x) (reconstruct f x) := by
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, reconstruct] using
    (ContinuousMap.evalCLM ℂ x).hasSum (summable_series hf).hasSum

theorem apply_eq_tsum {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (x : 𝕋) :
    reconstruct f x = ∑' m : ℤ, f m * fourier m x := (hasSum_apply hf x).tsum_eq.symm

theorem norm_reconstruct_le {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) :
    ‖reconstruct f‖ ≤ ∑' m : ℤ, ‖f m‖ := by
  simpa only [reconstruct, norm_smul, fourier_norm, mul_one] using
    norm_tsum_le_tsum_norm (summable_norm_series hf)

theorem norm_apply_le {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (x : 𝕋) :
    ‖reconstruct f x‖ ≤ ∑' m : ℤ, ‖f m‖ := by
  rw [apply_eq_tsum hf x]
  have hn : Summable (fun m : ℤ => ‖f m * fourier m x‖) := by
    simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using hf
  have hb := norm_tsum_le_tsum_norm hn
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using hb

theorem integrable_reconstruct {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) :
    Integrable (reconstruct f) Haar := by
  exact (integrable_const (∑' m : ℤ, ‖f m‖)).mono' (reconstruct f).continuous.aestronglyMeasurable
    (Eventually.of_forall (norm_apply_le hf))

theorem integrable_term (f : ℤ → ℂ) (n : ℤ) :
    Integrable (fun x : 𝕋 => f n * fourier n x) Haar := by
  apply (integrable_const ‖f n‖).mono' ((fourier n).continuous.const_mul (f n)).aestronglyMeasurable
  filter_upwards [] with x
  simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one, le_refl]

theorem hasSum_fourierCoeff {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (m : ℤ) :
    HasSum (fun n : ℤ => fourierCoeff (fun x : 𝕋 => f n * fourier n x) m)
      (fourierCoeff (reconstruct f) m) := by
  have hm (n : ℤ) : AEStronglyMeasurable
      (fun x : 𝕋 => fourier (-m) x • (f n * fourier n x)) Haar :=
    ((integrable_term f n).fourier_smul (-m)).aestronglyMeasurable
  have hb (n : ℤ) : ∀ᵐ x ∂Haar, ‖fourier (-m) x • (f n * fourier n x)‖ ≤ ‖f n‖ := by
    filter_upwards [] with x
    simp only [norm_smul, norm_mul, fourier_apply, Circle.norm_coe, one_mul, mul_one, le_refl]
  have hs := hasSum_integral_of_dominated_convergence (fun n (_ : 𝕋) => ‖f n‖) hm hb
    (Eventually.of_forall (fun _ => hf)) (integrable_const _)
    (Eventually.of_forall (fun x => (hasSum_apply hf x).const_smul (fourier (-m) x)))
  simpa only [fourierCoeff] using hs

theorem fourierCoeff_reconstruct {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (m : ℤ) :
    fourierCoeff (reconstruct f) m = f m := by
  classical
  have hz (n : ℤ) (hn : n ≠ m) : fourierCoeff (fun x : 𝕋 => f n * fourier n x) m = 0 := by
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_eq_of_ne hn.symm, mul_zero]
  have hh := (hasSum_fourierCoeff hf m).unique (hasSum_single m hz)
  rw [fourierCoeff.const_mul, fourierCoeff_fourier] at hh
  simpa only [Pi.single_eq_same, mul_one] using hh

theorem reconstruct_add {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) :
    reconstruct (f + g) = reconstruct f + reconstruct g := by
  simp only [reconstruct, Pi.add_apply, add_smul]
  exact (summable_series hf).tsum_add (summable_series hg)

theorem reconstruct_smul {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (c : ℂ) :
    reconstruct (c • f) = c • reconstruct f := by
  simp only [reconstruct, Pi.smul_apply, smul_eq_mul]
  simpa only [smul_smul] using (summable_series hf).tsum_const_smul c

end EulerLean.Patch.FourierReconstruction
