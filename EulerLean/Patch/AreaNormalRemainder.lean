/-
Actual full area remainder in source PDF84: (1+r)Nfull+(1+r)Lr−L(r+r²/2).
The same normal coefficients and proved derivative cancellation give genuine
W1 summability and bound132|ε|(2expρ+1)²E1E2 using only E1<=1/2.
Its actual reconstructed value equals the ORIGINALcanonical normal velocity
multiplied by the real profile, minus L of the actual area variable.
No area inverse/low-mode area chart or contour time evolution is assumed.
-/
import EulerLean.Patch.AreaLinearCommutator
import EulerLean.Patch.RadialNormalRemainderValue

noncomputable section
namespace EulerLean.Patch.AreaNormalRemainder
open CircularMultiplier WienerConvolution WienerLogDifference WienerNormalRemainder
open FourierAngularDerivative FourierRadialConstraints FourierReconstruction RadialNormalRemainder

def coefficients (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  RadialNormalRemainder.coefficients ε f + convolution f (RadialNormalRemainder.coefficients ε f) +
    AreaLinearCommutator.commutator ε f

theorem diagonal_summable {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (ε : ℝ) :
    Summable (fun m => ‖diagonal ε f m‖) := by
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf
  have hd := summable_derivativeCoefficients hc.2
  have hb := (CircularLogSeriesVelocity.summability_of_weighted hρ
    (AreaLinearCommutator.boundedPart_weighted ρ 1 ε hf).1).1
  have hsm : Summable (fun m => ‖((-ε : ℂ) • derivativeCoefficients f) m‖) := by
    simpa only [Pi.smul_apply, norm_smul] using hd.mul_left ‖(-ε : ℂ)‖
  rw [AreaLinearCommutator.diagonal_split]
  exact (hsm.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_add_le _ _)

theorem exact_area_transformation {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2) (ε : ℝ) :
    diagonal ε f + RadialNormalRemainder.coefficients ε f +
      convolution f (diagonal ε f + RadialNormalRemainder.coefficients ε f) -
        diagonal ε (AreaLinearCommutator.area f) = coefficients ε f := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hc := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1).1
  have hN := (CircularLogSeriesVelocity.summability_of_weighted hρ
    (RadialNormalRemainder.weighted_bound hρ hf hs ε).1).1
  rw [AreaLinearCommutator.convolution_add_right hc (diagonal_summable hρ hf1 ε) hN]
  have he := AreaLinearCommutator.area_commutator ε f
  unfold coefficients
  rw [← he]
  abel

theorem weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖coefficients ε f m‖) ∧
      wienerNorm ρ 1 (coefficients ε f) ≤
        132 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have hf1 := summable_lower (k := 1) hf
  have hf0 := summable_lower (k := 0) hf1.1
  have hN := RadialNormalRemainder.weighted_bound hρ hf hs ε
  have hN0 := summable_lower (k := 0) hN.1
  have hC := wiener_one_convolution hρ f (RadialNormalRemainder.coefficients ε f) hf1.1 hN.1
  have hB := AreaLinearCommutator.weighted_bound hρ hf1.1 ε
  have hA := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hN.1 hC.1
  have hA' := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hA.1 hB.1
  have hE1 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 f
  have hE2 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 2 f
  have hNN := RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 (RadialNormalRemainder.coefficients ε f)
  have hCN : wienerNorm ρ 1 (convolution f (RadialNormalRemainder.coefficients ε f)) ≤
      wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε f) := by
    have h10 := mul_le_mul_of_nonneg_left hN0.2 hE1
    have h01 := mul_le_mul_of_nonneg_right hf0.2 hNN
    have hb := hC.2.trans (add_le_add h10 h01)
    have hsmall := mul_le_mul_of_nonneg_right hs hNN
    nlinarith only [hb, hsmall]
  have hP := phase_one_le ρ
  have hP2 : 1 ≤ phase ρ ^ 2 := by nlinarith
  have hB' : wienerNorm ρ 1 (AreaLinearCommutator.commutator ε f) ≤
      3 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
    have h02 := hf0.2.trans hf1.2
    have hh := mul_le_mul_of_nonneg_right h02 hE1
    have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3 * |ε|)
    have hphase := mul_le_mul_of_nonneg_right hP2
      (by positivity : 0 ≤ 3 * |ε| * wienerNorm ρ 1 f * wienerNorm ρ 2 f)
    nlinarith only [hB.2, hh', hphase]
  refine ⟨hA'.1, ?_⟩
  have hb : wienerNorm ρ 1 (coefficients ε f) ≤
      wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε f) +
        wienerNorm ρ 1 (convolution f (RadialNormalRemainder.coefficients ε f)) +
          wienerNorm ρ 1 (AreaLinearCommutator.commutator ε f) :=
    hA'.2.trans (add_le_add hA.2 le_rfl)
  have hh := hb.trans (add_le_add (add_le_add hN.2 (hCN.trans hN.2)) hB')
  nlinarith only [hh, mul_nonneg (abs_nonneg ε)
    (mul_nonneg (sq_nonneg (phase ρ)) (mul_nonneg hE1 hE2))]


theorem angular_transformation {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2) (ε θ : ℝ) :
    angular (coefficients ε f) θ = (1 + angular f θ) *
      (angular (diagonal ε f) θ + angular (RadialNormalRemainder.coefficients ε f) θ) -
        angular (diagonal ε (AreaLinearCommutator.area f)) θ := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hc := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1).1
  have hL := diagonal_summable hρ hf1 ε
  have hN := (CircularLogSeriesVelocity.summability_of_weighted hρ
    (RadialNormalRemainder.weighted_bound hρ hf hs ε).1).1
  have hLN : Summable (fun m => ‖(diagonal ε f + RadialNormalRemainder.coefficients ε f) m‖) :=
    (hL.add hN).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_add_le _ _)
  have hC := (FourierReconstructionProduct.summable_norm_convolution hc hLN).1
  have hLC : Summable (fun m => ‖((diagonal ε f + RadialNormalRemainder.coefficients ε f) +
      convolution f (diagonal ε f + RadialNormalRemainder.coefficients ε f)) m‖) :=
    (hLN.add hC).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_add_le _ _)
  have hff := (wiener_one_convolution hρ f f hf1 hf1).1
  have hHalf := (weighted_smul ρ 1 (1/2 : ℂ) hff).1
  have hArea := (weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hf1 hHalf).1
  have hLa : Summable (fun m => ‖diagonal ε (AreaLinearCommutator.area f) m‖) :=
    diagonal_summable hρ hArea ε
  have he := congrArg (fun F : ℤ → ℂ => reconstruct F (θ : AddCircle (2 * Real.pi)))
    (exact_area_transformation hρ hf hs ε)
  rw [RadialNormalRemainderValue.reconstruct_sub hLC hLa, reconstruct_add hLN hC,
    reconstruct_add hL hN, FourierReconstructionProduct.reconstruct_convolution hc hLN,
    reconstruct_add hL hN] at he
  change angular (diagonal ε f) θ + angular (RadialNormalRemainder.coefficients ε f) θ +
    angular f θ * (angular (diagonal ε f) θ + angular (RadialNormalRemainder.coefficients ε f) θ) -
      angular (diagonal ε (AreaLinearCommutator.area f)) θ = angular (coefficients ε f) θ at he
  exact he.symm.trans (by ring)

theorem actual_normal_velocity {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    profile f θ * inner ℝ
      (RadialNormalProjection.normal (profile f θ) (deriv (profile f) θ) (Euler.kernelCircle 1 θ))
      (Euler.canonicalVelocity ((RadialDomain.domain (profile f)).indicator (fun _ => ε / Real.pi))
        (RadialDomain.contour (profile f) θ)) -
      (angular (diagonal ε (AreaLinearCommutator.area f)) θ).re = (angular (coefficients ε f) θ).re := by
  rw [RadialNormalRemainderValue.actual_normal_velocity hρ hf hs hr ε θ]
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ (summable_lower (k := 1) hf).1
  have hP := profile_complex hc.1 hr θ
  change (profile f θ : ℂ) = 1 + angular f θ at hP
  rw [angular_transformation hρ hf hs ε θ, ← hP]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, zero_mul, sub_zero]

end EulerLean.Patch.AreaNormalRemainder
