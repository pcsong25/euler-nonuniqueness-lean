/-
Actual derivative cancellation in the source PDF84 area-coordinate change
h=r+r²/2. The exact Fourier-convolution product rule proves that the
full circular multiplier commutator equals its bounded sign-multiplier
commutator. Genuine weighted summability precedes the bound3|ε|E0E1.
No area inverse/chart, contour equation or time evolution is assumed.
-/
import EulerLean.Patch.RadialNormalRemainder

noncomputable section
namespace EulerLean.Patch.AreaLinearCommutator
open CircularMultiplier WienerConvolution FourierAngularDerivative
open WienerLogDifference WienerNormalRemainder RadialNormalRemainder

def boundedPart (ε : ℝ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  Complex.I * (ε : ℂ) * (m.sign : ℂ) * f m

def area (f : ℤ → ℂ) : ℤ → ℂ := f + (1/2 : ℂ) • convolution f f

def commutator (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  convolution f (diagonal ε f) - (1/2 : ℂ) • diagonal ε (convolution f f)

def boundedCommutator (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  convolution f (boundedPart ε f) - (1/2 : ℂ) • boundedPart ε (convolution f f)

theorem summable_row {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) (m : ℤ) : Summable (fun n => f n * g (m-n)) := by
  have hi : Function.Injective (fun n : ℤ => (n,m-n)) := fun a b h => congrArg Prod.fst h
  have h := (hf.mul_norm hg).comp_injective hi
  apply Summable.of_norm
  simpa only [Function.comp_def, norm_mul] using h

theorem convolution_comm (f g : ℤ → ℂ) : convolution f g = convolution g f := by
  funext m
  rw [convolution_eq_tsum_sub, convolution_eq_tsum_sub,
    ← (Equiv.subLeft m).tsum_eq (fun n : ℤ => g n * f (m-n))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  apply tsum_congr
  intro n
  ring

theorem derivative_convolution {f g : ℤ → ℂ}
    (hf : Summable (fun m => ‖f m‖)) (hg : Summable (fun m => ‖g m‖))
    (hDf : Summable (fun m => ‖derivativeCoefficients f m‖))
    (hDg : Summable (fun m => ‖derivativeCoefficients g m‖)) :
    derivativeCoefficients (convolution f g) =
      convolution (derivativeCoefficients f) g + convolution f (derivativeCoefficients g) := by
  funext m
  have h1 := summable_row hDf hg m
  have h2 := summable_row hf hDg m
  simp only [derivativeCoefficients] at h1 h2
  simp only [derivativeCoefficients, Pi.add_apply, convolution_eq_tsum_sub]
  rw [← h1.tsum_add h2, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [Int.cast_sub, Complex.ofReal_sub]
  ring

theorem diagonal_split (ε : ℝ) (f : ℤ → ℂ) :
    diagonal ε f = (-ε : ℂ) • derivativeCoefficients f + boundedPart ε f := by
  funext m
  simp only [diagonal, frequency, boundedPart, derivativeCoefficients,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_intCast]
  ring

theorem boundedPart_weighted (ρ : ℝ) (k : ℕ) (ε : ℝ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖boundedPart ε f m‖) ∧
      wienerNorm ρ k (boundedPart ε f) ≤ |ε| * wienerNorm ρ k f := by
  have hb (m : ℤ) : ‖boundedPart ε f m‖ ≤ |ε| * ‖f m‖ := by
    simp only [boundedPart, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (CircularLogSeriesVelocity.norm_sign_le m) (abs_nonneg ε)) (norm_nonneg _)).trans_eq (by ring)
  have hpoint (m : ℤ) : weight ρ k m * ‖boundedPart ε f m‖ ≤ |ε| * (weight ρ k m * ‖f m‖) := by
    nlinarith only [mul_le_mul_of_nonneg_left (hb m) (weight_pos ρ k m).le]
  have hs := (hf.mul_left |ε|).of_nonneg_of_le
    (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)) hpoint
  exact ⟨hs, (Summable.tsum_le_tsum hpoint hs (hf.mul_left |ε|)).trans_eq (hf.tsum_mul_left _)⟩


theorem convolution_add_right {f g h : ℤ → ℂ}
    (hf : Summable (fun m => ‖f m‖)) (hg : Summable (fun m => ‖g m‖))
    (hh : Summable (fun m => ‖h m‖)) :
    convolution f (g + h) = convolution f g + convolution f h := by
  funext m
  simp only [convolution_eq_tsum_sub, Pi.add_apply]
  rw [← (summable_row hf hg m).tsum_add (summable_row hf hh m)]
  apply tsum_congr
  intro n
  ring

theorem convolution_smul_right (c : ℂ) (f g : ℤ → ℂ) :
    convolution f (c • g) = c • convolution f g := by
  funext m
  simp only [convolution_eq_tsum_sub, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

theorem area_commutator (ε : ℝ) (f : ℤ → ℂ) :
    diagonal ε f + convolution f (diagonal ε f) - diagonal ε (area f) = commutator ε f := by
  funext m
  simp only [commutator, area, diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem commutator_eq_bounded {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (ε : ℝ) :
    commutator ε f = boundedCommutator ε f := by
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf
  have hd := summable_derivativeCoefficients hc.2
  have hb := (CircularLogSeriesVelocity.summability_of_weighted hρ (boundedPart_weighted ρ 1 ε hf).1).1
  have hsm : Summable (fun m => ‖((-ε : ℂ) • derivativeCoefficients f) m‖) := by
    simpa only [Pi.smul_apply, norm_smul] using hd.mul_left ‖(-ε : ℂ)‖
  unfold commutator boundedCommutator
  rw [diagonal_split ε f, convolution_add_right hc.1 hsm hb, convolution_smul_right,
    diagonal_split ε (convolution f f), derivative_convolution hc.1 hc.1 hd hd,
    convolution_comm (derivativeCoefficients f) f]
  funext m
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖commutator ε f m‖) ∧
      wienerNorm ρ 1 (commutator ε f) ≤
        3 * |ε| * wienerNorm ρ 0 f * wienerNorm ρ 1 f := by
  have hf0 := summable_lower (k := 0) hf
  have hB0 := boundedPart_weighted ρ 0 ε hf0.1
  have hB1 := boundedPart_weighted ρ 1 ε hf
  have hC := wiener_one_convolution hρ f (boundedPart ε f) hf hB1.1
  have hff := wiener_one_convolution hρ f f hf hf
  have hBff := boundedPart_weighted ρ 1 ε hff.1
  have hh := weighted_smul ρ 1 (1/2 : ℂ) hBff.1
  have hsub := weighted_sub_bound ρ 1 hC.1 hh.1
  rw [commutator_eq_bounded hρ hf ε]
  refine ⟨hsub.1, ?_⟩
  have h0 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 0 f
  have h1 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 f
  have hCb : wienerNorm ρ 1 (convolution f (boundedPart ε f)) ≤
      2 * |ε| * wienerNorm ρ 0 f * wienerNorm ρ 1 f := by
    have h10 := mul_le_mul_of_nonneg_left hB0.2 h1
    have h01 := mul_le_mul_of_nonneg_left hB1.2 h0
    exact (hC.2.trans (add_le_add h10 h01)).trans_eq (by ring)
  have hBb : wienerNorm ρ 1 ((1/2 : ℂ) • boundedPart ε (convolution f f)) ≤
      |ε| * wienerNorm ρ 0 f * wienerNorm ρ 1 f := by
    rw [hh.2]
    norm_num only [norm_div, norm_one, Complex.norm_ofNat]
    have hb := hBff.2.trans (mul_le_mul_of_nonneg_left hff.2 (abs_nonneg ε))
    nlinarith only [hb]
  exact (hsub.2.trans (add_le_add hCb hBb)).trans_eq (by ring)

end EulerLean.Patch.AreaLinearCommutator
