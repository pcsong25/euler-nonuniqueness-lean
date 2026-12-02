import EulerLean.Patch.TwoAngleFourierReconstruction
import EulerLean.Patch.WienerDividedDifference
import EulerLean.Patch.WienerProjections

/-!
# The infinite T-plus coefficient array is an actual divided difference

The source pair-array is reconstructed as a continuous two-angle function.
Its coefficient telescoping identity, actual summable axis series and
frequency shifts give the numerator identity before division. The
quotient formula is asserted only when the two circle points differ.
The same continuous reconstruction remains defined on the diagonal;
no equality with a totalized 0/0 quotient is claimed there.
-/

noncomputable section
namespace EulerLean.Patch.WienerDividedDifferenceFunctions
open Set Filter Complex WienerConvolution WienerDividedDifference
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def firstAxis (f : ℤ → ℂ) (p : ℤ × ℤ) : ℂ := f p.1 * (Pi.single 0 1 : ℤ → ℂ) p.2
def secondAxis (f : ℤ → ℂ) (p : ℤ × ℤ) : ℂ := (Pi.single 0 1 : ℤ → ℂ) p.1 * f p.2
def shift (e : ℤ × ℤ) (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ := f (p - e)

theorem summable_norm_delta : Summable (fun m : ℤ => ‖(Pi.single 0 1 : ℤ → ℂ) m‖) := by
  classical
  simpa only [Pi.single_apply, apply_ite, norm_one, norm_zero] using
    (hasSum_ite_eq 0 (1 : ℝ)).summable

theorem summable_norm_firstAxis {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) :
    Summable (fun p => ‖firstAxis f p‖) := hf.mul_norm summable_norm_delta

theorem summable_norm_secondAxis {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) :
    Summable (fun p => ‖secondAxis f p‖) := summable_norm_delta.mul_norm hf

theorem reconstruct_firstAxis {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct (firstAxis f) x =
      FourierReconstruction.reconstruct f x.1 := by
  classical
  have hs := summable_norm_firstAxis hf
  have hphase := (TwoAngleFourierReconstruction.hasSum_apply hs x).summable
  rw [TwoAngleFourierReconstruction.apply_eq_tsum hs x, hphase.tsum_prod,
    FourierReconstruction.apply_eq_tsum hf x.1]
  simp [firstAxis, Pi.single_apply]

theorem reconstruct_secondAxis {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct (secondAxis f) x =
      FourierReconstruction.reconstruct f x.2 := by
  classical
  have hs := summable_norm_secondAxis hf
  have hphase := (TwoAngleFourierReconstruction.hasSum_apply hs x).summable
  rw [TwoAngleFourierReconstruction.apply_eq_tsum hs x, hphase.tsum_prod,
    FourierReconstruction.apply_eq_tsum hf x.2]
  rw [tsum_eq_single 0]
  · simp [secondAxis]
  · intro a ha
    simp [secondAxis, ha]

theorem summable_norm_shift {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (e : ℤ × ℤ) :
    Summable (fun p => ‖shift e f p‖) :=
  hf.comp_injective (fun _ _ h => sub_left_inj.mp h)

theorem convolution_single_shift (e : ℤ × ℤ) (f : ℤ × ℤ → ℂ) :
    convolution (Pi.single e 1) f = shift e f := by
  classical
  funext p
  rw [convolution_eq_tsum_sub, tsum_eq_single e]
  · simp only [Pi.single_eq_same, one_mul, shift]
  · intro q hq
    rw [Pi.single_eq_of_ne hq, zero_mul]

theorem reconstruct_shift {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖)) (e : ℤ × ℤ) :
    TwoAngleFourierReconstruction.reconstruct (shift e f) =
      TwoAngleFourierReconstruction.character e * TwoAngleFourierReconstruction.reconstruct f := by
  have he : Summable (fun p : ℤ × ℤ => ‖(Pi.single e 1 : ℤ × ℤ → ℂ) p‖) := by
    classical
    simpa only [Pi.single_apply, apply_ite, norm_one, norm_zero] using (hasSum_ite_eq e (1 : ℝ)).summable
  rw [← convolution_single_shift, TwoAngleFourierReconstruction.reconstruct_convolution he hf,
    TwoAngleFourierReconstruction.reconstruct_single, one_smul]

theorem reconstruct_sub {f g : ℤ × ℤ → ℂ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) :
    TwoAngleFourierReconstruction.reconstruct (f - g) =
      TwoAngleFourierReconstruction.reconstruct f - TwoAngleFourierReconstruction.reconstruct g := by
  simp only [TwoAngleFourierReconstruction.reconstruct, Pi.sub_apply, sub_smul]
  exact (TwoAngleFourierReconstruction.summable_series hf).tsum_sub
    (TwoAngleFourierReconstruction.summable_series hg)

theorem plus_array_difference (f : ℤ → ℂ) :
    shift (1, 0) (plusCoefficients f) - shift (0, 1) (plusCoefficients f) =
      shift (1, 0) (firstAxis f) - shift (0, 1) (secondAxis f) := by
  classical
  funext p
  rcases p with ⟨a, b⟩
  simp only [Pi.sub_apply, shift, firstAxis, secondAxis, Prod.fst_sub, Prod.snd_sub,
    sub_zero, Pi.single_apply, plusCoefficients]
  have he : a - 1 + b = a + (b - 1) := by omega
  rw [he]
  split_ifs <;> simp_all <;> omega

theorem plus_numerator {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hp : Summable (fun p => ‖plusCoefficients f p‖)) (x : 𝕋 × 𝕋) :
    (fourier 1 x.1 - fourier 1 x.2) *
        TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x =
      fourier 1 x.1 * FourierReconstruction.reconstruct f x.1 -
        fourier 1 x.2 * FourierReconstruction.reconstruct f x.2 := by
  have heq := congrArg (fun c => TwoAngleFourierReconstruction.reconstruct c x)
    (plus_array_difference f)
  rw [reconstruct_sub (summable_norm_shift hp (1, 0)) (summable_norm_shift hp (0, 1)),
    reconstruct_sub (summable_norm_shift (summable_norm_firstAxis hf) (1, 0))
      (summable_norm_shift (summable_norm_secondAxis hf) (0, 1)),
    reconstruct_shift hp (1, 0), reconstruct_shift hp (0, 1),
    reconstruct_shift (summable_norm_firstAxis hf) (1, 0),
    reconstruct_shift (summable_norm_secondAxis hf) (0, 1)] at heq
  simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    TwoAngleFourierReconstruction.character_apply, fourier_zero,
    one_mul, mul_one, reconstruct_firstAxis hf x, reconstruct_secondAxis hf x] at heq
  simpa only [sub_mul] using heq

theorem plus_offDiagonal {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖))
    (x : 𝕋 × 𝕋) (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x =
      (fourier 1 x.1 * FourierReconstruction.reconstruct f x.1 -
        fourier 1 x.2 * FourierReconstruction.reconstruct f x.2) /
          (fourier 1 x.1 - fourier 1 x.2) := by
  have h0 : Summable (fun m => ‖f m‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m))
  have hp := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 (plus_bound ρ 0 f hf).1
  exact (eq_div_iff (sub_ne_zero.mpr hx)).mpr (by
    simpa only [mul_comm] using plus_numerator h0 hp x)

theorem hasSum_plus_apply {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) (x : 𝕋 × 𝕋) :
    HasSum (fun p : ℤ × ℤ => plusCoefficients f p *
      (fourier p.1 x.1 * fourier p.2 x.2))
        (TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x) :=
  TwoAngleFourierReconstruction.hasSum_apply
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 (plus_bound ρ 0 f hf).1) x

theorem norm_plus_le {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) :
    ‖TwoAngleFourierReconstruction.reconstruct (plusCoefficients f)‖ ≤
      CircularMultiplier.wienerNorm ρ 1 f :=
  (TwoAngleFourierReconstruction.norm_reconstruct_le_pairWienerNorm hρ 0
    (plus_bound ρ 0 f hf).1).trans (plus_bound ρ 0 f hf).2

end EulerLean.Patch.WienerDividedDifferenceFunctions
