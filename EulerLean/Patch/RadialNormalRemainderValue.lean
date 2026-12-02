/-
The same actual coefficients reconstruct the literal physical normal remainder
of the ORIGINAL canonical radial-patch velocity at every boundary angle.
Source PDF82–84, equations(7.13)–(7.16). Genuine sums precede reconstruction
and products. Fixed real graph only; no contour evolution is assumed.
-/
import EulerLean.Patch.RadialNormalRemainder
import EulerLean.Patch.RadialNormalQuotientReality

noncomputable section
namespace EulerLean.Patch.RadialNormalRemainderValue
open CircularMultiplier WienerConvolution FourierAngularDerivative FourierRadialConstraints
open RadialNormalRemainder RegularLogRemainderVelocity FourierReconstruction
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem reconstruct_sub {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) : reconstruct (f - g) = reconstruct f - reconstruct g := by
  have hn : Summable (fun m => ‖((-1 : ℂ) • g) m‖) := by simpa using hg
  have he : f - g = f + (-1 : ℂ) • g := by simp only [neg_one_smul, sub_eq_add_neg]
  rw [he, reconstruct_add hf hn, reconstruct_smul hg]
  simp only [neg_one_smul, sub_eq_add_neg]

theorem negative_mode (θ : ℝ) : fourier (-1) (θ : 𝕋) = LogKernelConvolution.boundaryMode (-1) θ := by
  simp only [LogKernelConvolution.boundaryMode, CircularLogFourier.fourier_coe_source]

theorem negative_exp (θ : ℝ) : fourier (-1) (θ : 𝕋) = Complex.exp (-Complex.I * θ) := by
  rw [CircularLogFourier.fourier_coe_source]
  congr 1
  push_cast
  ring

theorem transverse_value {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2) (ε θ : ℝ) :
    angular (transverse ε f) θ = (((LogKernelConvolution.boundaryMode (-1) θ *
      (RegularLogSeriesVelocity.totalVelocity ε f θ + RegularLogRemainderIntegral.velocity ε f (θ : 𝕋))).im : ℝ) : ℂ) := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hL := (CircularLinearVelocityCoefficients.tangential_weighted hρ 1 ε hf1).1
  have hV := velocity_bounds hρ hf hs ε
  have hT := (WienerTangentialProjection.weighted_bound hρ 1 hV.2.1).1
  have hLn := (CircularLogSeriesVelocity.summability_of_weighted hρ hL).1
  have hVn := (CircularLogSeriesVelocity.summability_of_weighted hρ hV.2.1).1
  have hTn := (CircularLogSeriesVelocity.summability_of_weighted hρ hT).1
  change reconstruct (_ + _) (θ : 𝕋) = _
  rw [reconstruct_add hLn hTn]
  change angular (CircularLinearVelocityCoefficients.tangential ε f) θ +
    reconstruct (WienerTangentialProjection.tangential (velocityCoefficients ε f)) (θ : 𝕋) = _
  rw [CircularLinearVelocityCoefficients.actual_tangential hρ hf1 ε θ,
    WienerTangentialProjection.reconstruct_tangential hVn, ← negative_exp, negative_mode]
  rw [congrFun (RegularLogRemainderIntegral.velocity_eq_reconstruct hρ hf hs ε) (θ : 𝕋)]
  simp only [mul_add, Complex.add_im, Complex.ofReal_add]

theorem actual_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    angular (coefficients ε f) θ = ((RadialSelfNormalExpansion.remainder ε f θ : ℝ) : ℂ) := by
  have hV := velocity_bounds hρ hf hs ε
  have hR := (WienerRadialProjection.radial_weighted hρ 1 hV.2.1).1
  have hS := NormalQuotientCoefficients.full_weighted_bounds hρ hf hs
  have hT := transverse_bounds hρ hf hs ε
  have hf1 := WienerNormalRemainder.summable_lower (k := 1) hf
  have hf0 := WienerNormalRemainder.summable_lower (k := 0) hf1.1
  have hQ := (NormalQuotientCoefficients.weighted_bounds hρ hf (hf0.2.trans hs)).2.1
  have hC := (weighted_smul ρ 1 (ε : ℂ) hQ).1
  have hP := (wiener_one_convolution hρ _ _ hS.2.1 hT.2.1).1
  have hB := (weighted_sub_bound ρ 1 hR hP).1
  have hn {F : ℤ → ℂ} (hF : Summable (fun m => weight ρ 1 m * ‖F m‖)) :=
    (CircularLogSeriesVelocity.summability_of_weighted hρ hF).1
  change reconstruct (_ - _ - _) (θ : 𝕋) = _
  rw [reconstruct_sub (hn hB) (hn hC), reconstruct_sub (hn hR) (hn hP), ContinuousMap.sub_apply, ContinuousMap.sub_apply,
    WienerRadialProjection.reconstruct_radial (hn hV.2.1),
    FourierReconstructionProduct.reconstruct_convolution (hn hS.2.1) (hn hT.2.1),
    reconstruct_smul (hn hQ)]
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← congrFun (RegularLogRemainderIntegral.velocity_eq_reconstruct hρ hf hs ε) (θ : 𝕋)]
  change ((fourier (-1) (θ : 𝕋) * RegularLogRemainderIntegral.velocity ε f (θ : 𝕋)).re : ℂ) -
    angular (NormalQuotientCoefficients.full f) θ * angular (transverse ε f) θ -
      (ε : ℂ) * angular (NormalQuotientCoefficients.remainder f) θ = _
  rw [negative_mode, RadialNormalQuotientReality.actual_full hρ hf hs hr,
    RadialNormalQuotientReality.actual_remainder hρ hf hs hr, transverse_value hρ hf hs]
  simp only [RadialSelfNormalExpansion.remainder, Complex.ofReal_sub, Complex.ofReal_mul]

theorem actual_normal_velocity {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    inner ℝ (RadialNormalProjection.normal (profile f θ) (deriv (profile f) θ) (Euler.kernelCircle 1 θ))
      (Euler.canonicalVelocity ((RadialDomain.domain (profile f)).indicator (fun _ => ε / Real.pi))
        (RadialDomain.contour (profile f) θ)) =
      (angular (diagonal ε f) θ).re + (angular (coefficients ε f) θ).re := by
  rw [actual_remainder hρ hf hs hr ε θ, Complex.ofReal_re]
  exact RadialSelfNormalExpansion.actual_normal_velocity hρ hf hs hr ε θ


theorem actual_remainder_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    |RadialSelfNormalExpansion.remainder ε f θ| ≤
      64 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have hN := weighted_bound hρ hf hs ε
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ hN.1).1
  have hb : (∑' m, ‖coefficients ε f m‖) ≤ wienerNorm ρ 1 (coefficients ε f) :=
    Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (norm_nonneg _)
      (WienerProjections.one_le_weight hρ 1 m)) hn hN.1
  have ha := norm_apply_le hn (θ : 𝕋)
  change ‖angular (coefficients ε f) θ‖ ≤ _ at ha
  rw [actual_remainder hρ hf hs hr ε θ, Complex.norm_real, Real.norm_eq_abs] at ha
  exact (ha.trans hb).trans hN.2

end EulerLean.Patch.RadialNormalRemainderValue
