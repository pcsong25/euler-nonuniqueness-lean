import EulerLean.Patch.FourierReconstruction

/-!
# Actual two-angle Fourier reconstruction and multiplication

Source PDF pp.83--84. The character at (m,n) is the product of the
actual circle characters at the two angles. Reconstruction is a genuine
Banach sum in C(T x T,C). Absolute summability precedes evaluation, every
norm comparison and the double-series/frequency-fiber interchange.

The source nonnegative-radius pair weights dominate one at every natural
order, so their genuine weighted summability supplies the required
unweighted summability. Actual pointwise multiplication is proved equal
to reconstruction of the actual discrete coefficient convolution.

No contour equation, logarithm identity or infinite divided-difference
quotient identification is assumed or asserted by this foundational slice.
-/

noncomputable section
namespace EulerLean.Patch.TwoAngleFourierReconstruction
open Set Filter MeasureTheory Complex WienerConvolution
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def character (p : ℤ × ℤ) : C(𝕋 × 𝕋, ℂ) where
  toFun x := fourier p.1 x.1 * fourier p.2 x.2
  continuous_toFun := ((fourier p.1).continuous.comp continuous_fst).mul
    ((fourier p.2).continuous.comp continuous_snd)

theorem character_apply (p : ℤ × ℤ) (x : 𝕋 × 𝕋) :
    character p x = fourier p.1 x.1 * fourier p.2 x.2 := rfl

theorem norm_character_apply (p : ℤ × ℤ) (x : 𝕋 × 𝕋) : ‖character p x‖ = 1 := by
  simp only [character_apply, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

theorem norm_character (p : ℤ × ℤ) : ‖character p‖ = 1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr (fun x => (norm_character_apply p x).le)
  · exact (norm_character_apply p (0, 0)).symm.le.trans ((character p).norm_coe_le_norm (0, 0))

theorem character_add (p q : ℤ × ℤ) : character (p + q) = character p * character q := by
  ext x
  simp only [character_apply, Prod.fst_add, Prod.snd_add, fourier_add, ContinuousMap.mul_apply]
  ring

theorem character_zero : character (0 : ℤ × ℤ) = 1 := by
  ext x
  simp only [character_apply, Prod.fst_zero, Prod.snd_zero, fourier_zero,
    ContinuousMap.one_apply, one_mul]

def reconstruct (f : ℤ × ℤ → ℂ) : C(𝕋 × 𝕋, ℂ) := ∑' p, f p • character p

theorem summable_norm_series {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) :
    Summable (fun p => ‖f p • character p‖) := by
  simpa only [norm_smul, norm_character, mul_one] using hf

theorem summable_series {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) :
    Summable (fun p => f p • character p) := (summable_norm_series hf).of_norm

theorem hasSum_apply {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (x : 𝕋 × 𝕋) :
    HasSum (fun p => f p * (fourier p.1 x.1 * fourier p.2 x.2)) (reconstruct f x) := by
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
    character_apply, reconstruct] using
    (ContinuousMap.evalCLM ℂ x).hasSum (summable_series hf).hasSum

theorem apply_eq_tsum {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (x : 𝕋 × 𝕋) :
    reconstruct f x = ∑' p, f p * (fourier p.1 x.1 * fourier p.2 x.2) :=
  (hasSum_apply hf x).tsum_eq.symm

theorem norm_reconstruct_le {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) :
    ‖reconstruct f‖ ≤ ∑' p, ‖f p‖ := by
  simpa only [reconstruct, norm_smul, norm_character, mul_one] using
    norm_tsum_le_tsum_norm (summable_norm_series hf)

theorem norm_apply_le {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (x : 𝕋 × 𝕋) :
    ‖reconstruct f x‖ ≤ ∑' p, ‖f p‖ :=
  ((reconstruct f).norm_coe_le_norm x).trans (norm_reconstruct_le hf)

theorem one_le_pairWeight {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (p : ℤ × ℤ) :
    1 ≤ pairWeight ρ k p := by
  unfold pairWeight
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]))
    (Real.one_le_exp_iff.mpr (mul_nonneg hρ (add_nonneg (abs_nonneg _) (abs_nonneg _))))

theorem summable_of_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {f : ℤ × ℤ → ℂ}
    (hf : Summable (fun p => pairWeight ρ k p * ‖f p‖)) : Summable (fun p => ‖f p‖) :=
  hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => le_mul_of_one_le_left (norm_nonneg _) (one_le_pairWeight hρ k p))

theorem norm_reconstruct_le_pairWienerNorm {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ)
    {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => pairWeight ρ k p * ‖f p‖)) :
    ‖reconstruct f‖ ≤ pairWienerNorm ρ k f := by
  have hs := summable_of_weighted hρ k hf
  exact (norm_reconstruct_le hs).trans (Summable.tsum_le_tsum
    (fun p => le_mul_of_one_le_left (norm_nonneg _) (one_le_pairWeight hρ k p)) hs hf)

theorem reconstruct_add {f g : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖))
    (hg : Summable (fun p => ‖g p‖)) : reconstruct (f + g) = reconstruct f + reconstruct g := by
  simp only [reconstruct, Pi.add_apply, add_smul]
  exact (summable_series hf).tsum_add (summable_series hg)

theorem reconstruct_smul {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (c : ℂ) :
    reconstruct (c • f) = c • reconstruct f := by
  simp only [reconstruct, Pi.smul_apply, smul_eq_mul]
  simpa only [smul_smul] using (summable_series hf).tsum_const_smul c

theorem reconstruct_single (p : ℤ × ℤ) (c : ℂ) :
    reconstruct (Pi.single p c) = c • character p := by
  classical
  unfold reconstruct
  rw [tsum_eq_single p]
  · simp only [Pi.single_eq_same]
  · intro q hq
    rw [Pi.single_eq_of_ne hq, zero_smul]

theorem reconstruct_unit : reconstruct (Pi.single (0 : ℤ × ℤ) (1 : ℂ)) = 1 := by
  rw [reconstruct_single, character_zero, one_smul]

theorem summable_norm_convolution {f g : ℤ × ℤ → ℂ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) :
    Summable (fun p => ‖convolution f g p‖) ∧
      (∑' p, ‖convolution f g p‖) ≤ (∑' p, ‖f p‖) * ∑' p, ‖g p‖ := by
  have hh := weighted_algebra_bound (fun _ : ℤ × ℤ => (1 : ℝ)) (fun _ => le_rfl)
    (fun _ _ => by norm_num) f g (by simpa only [one_mul] using hf)
      (by simpa only [one_mul] using hg)
  simpa only [one_mul] using hh.2

theorem character_product (f g : ℤ × ℤ → ℂ) (p q : ℤ × ℤ) :
    (f p • character p) * (g q • character q) = (f p * g q) • character (p + q) := by
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, character_add]
  ring

theorem reconstruct_convolution {f g : ℤ × ℤ → ℂ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) :
    reconstruct (convolution f g) = reconstruct f * reconstruct g := by
  have hNorm : Summable (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      ‖(f p.1 • character p.1) * (g p.2 • character p.2)‖) := by
    apply (hf.mul_norm hg).congr
    intro p
    rw [character_product, norm_smul, norm_character, mul_one]
  have hs := (summable_series hf).hasSum.mul (summable_series hg).hasSum hNorm.of_norm
  have hFiber := hs.tsum_fiberwise (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1 + p.2)
  have heq (n : ℤ × ℤ) :
      (∑' p : (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 + q.2) ⁻¹' {n},
        (f p.1.1 • character p.1.1) * (g p.1.2 • character p.1.2)) =
          convolution f g n • character n := by
    rw [convolution_eq_fiber_tsum]
    calc
      _ = ∑' p : (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 + q.2) ⁻¹' {n},
          (f p.1.1 * g p.1.2) • character n := by
        apply tsum_congr
        intro p
        rw [character_product, show p.1.1 + p.1.2 = n from p.property]
      _ = _ := ((absolute_convolution_rows f g hf hg n).of_norm).tsum_smul_const (character n)
  simpa only [heq, reconstruct] using hFiber.tsum_eq

theorem reconstruct_convolution_of_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ)
    {f g : ℤ × ℤ → ℂ}
    (hf : Summable (fun p => pairWeight ρ k p * ‖f p‖))
    (hg : Summable (fun p => pairWeight ρ k p * ‖g p‖)) :
    reconstruct (convolution f g) = reconstruct f * reconstruct g :=
  reconstruct_convolution (summable_of_weighted hρ k hf) (summable_of_weighted hρ k hg)

theorem convolution_apply {f g : ℤ × ℤ → ℂ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) (x : 𝕋 × 𝕋) :
    reconstruct (convolution f g) x = reconstruct f x * reconstruct g x := by
  rw [reconstruct_convolution hf hg, ContinuousMap.mul_apply]

end EulerLean.Patch.TwoAngleFourierReconstruction
