import EulerLean.Patch.FourierReconstruction

/-!
# Actual pointwise products of reconstructed Fourier series

Absolute summability of the coefficient convolution is proved first.
The genuine absolutely summable double series of continuous functions
is then partitioned by its sum frequency. The character product identity
identifies every fiber with the ACTUAL discrete convolution coefficient.
This proves equality as continuous functions, not only formally as
coefficient arrays. No Fourier-product identity is assumed.
-/

noncomputable section
namespace EulerLean.Patch.FourierReconstructionProduct

open Set Filter MeasureTheory Complex FourierReconstruction WienerConvolution
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem summable_norm_convolution {f g : ℤ → ℂ}
    (hf : Summable (fun m => ‖f m‖)) (hg : Summable (fun m => ‖g m‖)) :
    Summable (fun m => ‖convolution f g m‖) ∧
      (∑' m, ‖convolution f g m‖) ≤ (∑' m, ‖f m‖) * ∑' m, ‖g m‖ := by
  have hw (m : ℤ) : 1 ≤ (fun _ : ℤ => (1 : ℝ)) m := le_rfl
  have hmul (a b : ℤ) : (1 : ℝ) ≤ 1 * 1 := by norm_num
  have hh := weighted_algebra_bound (fun _ : ℤ => (1 : ℝ)) hw hmul f g
    (by simpa only [one_mul] using hf) (by simpa only [one_mul] using hg)
  simpa only [one_mul] using hh.2

theorem character_product (f g : ℤ → ℂ) (a b : ℤ) :
    (f a • (fourier a : C(𝕋, ℂ))) * (g b • fourier b) =
      (f a * g b) • fourier (a + b) := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, fourier_add]
  ring

theorem reconstruct_convolution {f g : ℤ → ℂ}
    (hf : Summable (fun m => ‖f m‖)) (hg : Summable (fun m => ‖g m‖)) :
    reconstruct (convolution f g) = reconstruct f * reconstruct g := by
  have hNorm : Summable (fun p : ℤ × ℤ =>
      ‖(f p.1 • (fourier p.1 : C(𝕋, ℂ))) * (g p.2 • fourier p.2)‖) := by
    apply (hf.mul_norm hg).congr
    intro p
    rw [character_product, norm_smul, fourier_norm, mul_one]
  have hs := (summable_series hf).hasSum.mul (summable_series hg).hasSum hNorm.of_norm
  have hFiber := hs.tsum_fiberwise (fun p : ℤ × ℤ => p.1 + p.2)
  have heq (n : ℤ) :
      (∑' p : (fun q : ℤ × ℤ => q.1 + q.2) ⁻¹' {n},
        (f p.1.1 • (fourier p.1.1 : C(𝕋, ℂ))) * (g p.1.2 • fourier p.1.2)) =
        convolution f g n • fourier n := by
    rw [convolution_eq_fiber_tsum]
    calc
      _ = ∑' p : (fun q : ℤ × ℤ => q.1 + q.2) ⁻¹' {n},
          (f p.1.1 * g p.1.2) • (fourier n : C(𝕋, ℂ)) := by
        apply tsum_congr
        intro p
        rw [character_product, show p.1.1 + p.1.2 = n from p.property]
      _ = _ := ((absolute_convolution_rows f g hf hg n).of_norm).tsum_smul_const (fourier n)
  simpa only [heq, reconstruct] using hFiber.tsum_eq

end EulerLean.Patch.FourierReconstructionProduct
