import EulerLean.Patch.RegularLogSeriesVelocity
import EulerLean.Patch.RegularLogRemainderIntegral
import EulerLean.Patch.RegularChordRemainder
import EulerLean.Patch.SingularContour
import EulerLean.Patch.FourierRadialConstraints

/-!
# Actual canonical self-velocity and its circular expansion

Source PDF pp.82--84. For the genuine positive C1 real radial graph, the
ORIGINAL canonical convolution of epsilon/pi times its actual domain
indicator is evaluated at EVERY boundary angle. The existing singular
contour theorem and actual real chord-log identity give the circular term,
the actual first-order integral, and the actual three-term nonlinear row.

The contour and its derivative are derived from the physical profile and
its genuinely summable Fourier series. All three tested terms are L1
BEFORE their integrals are combined. The remainder is identified with its
actual reconstructed coefficient array and has bound8|epsilon|E1^2.
No prescribed contour equation, self-velocity expansion or integrability
is supplied as an input oracle. This is a fixed-graph velocity expansion;
full radial dynamics, chart/area reduction and evolution remain open.
-/

noncomputable section
namespace EulerLean.Patch.RadialSelfVelocityExpansion
open Set Filter MeasureTheory Complex CircularMultiplier FourierAngularDerivative
open FourierRadialConstraints CircularLogSeriesVelocity LogKernelConvolution
open scoped Interval
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem kernelCircle_eq_mode (θ : ℝ) : Euler.kernelCircle 1 θ = boundaryMode 1 θ := by
  rw [← DiskVelocity.circleMap_eq_kernelCircle]
  simp only [circleMap, boundaryMode, Int.cast_one, mul_one, Complex.ofReal_one, zero_add, one_mul]
  congr 1
  ring

theorem profile_regularity {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2) :
    ContDiff ℝ 1 (profile f) ∧ (∀ θ, 0 < profile f θ) ∧
      Function.Periodic (profile f) (2 * Real.pi) := by
  have hc := summability_of_weighted hρ hf
  have hb : (∑' m, ‖f m‖) ≤ wienerNorm ρ 1 f := Summable.tsum_le_tsum
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m)) hc.1 hf
  exact ⟨contDiff_one_profile hc.1 hc.2,
    profile_positive hc.1 ((hb.trans hs).trans_lt (by norm_num)), periodic_profile f⟩

theorem actual_contour {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m, f (-m) = star (f m)) :
    RadialDomain.contour (profile f) = fun β => boundaryMode 1 β + perturbation f β := by
  funext β
  rw [RadialDomain.contour, kernelCircle_eq_mode, Complex.real_smul]
  rw [profile_complex hf hr β]
  change (1 + angular f β) * boundaryMode 1 β = _
  unfold perturbation
  ring

theorem actual_contour_derivative {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hd : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖))
    (hr : ∀ m, f (-m) = star (f m)) (β : ℝ) :
    deriv (RadialDomain.contour (profile f)) β = boundaryModeDerivative 1 β + deriv (perturbation f) β := by
  rw [actual_contour hf hr]
  exact ((hasDerivAt_boundaryMode 1 β).add (hasDerivAt_perturbation hf hd β)).deriv.trans
    (by rw [(hasDerivAt_perturbation hf hd β).deriv])

theorem contour_chord (f : ℤ → ℂ) (θ β : ℝ) :
    RadialDomain.contour (profile f) θ - RadialDomain.contour (profile f) β =
      RegularChordRemainder.radialChord f θ β := by
  unfold RadialDomain.contour RegularChordRemainder.radialChord profile angular
  rw [kernelCircle_eq_mode θ, kernelCircle_eq_mode β]
  simp only [boundaryMode, CircularLogFourier.fourier_coe_source, Int.cast_one, mul_one]

theorem ae_density_expansion {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    ∀ᵐ β : ℝ ∂volume,
      Real.log ‖RadialDomain.contour (profile f) θ - RadialDomain.contour (profile f) β‖ •
          deriv (RadialDomain.contour (profile f)) β =
        (CircularLogFourier.L0 (θ - β) : ℂ) * boundaryModeDerivative 1 β +
          RegularLogSeriesVelocity.totalDensity f θ β +
            RegularLogRemainderIntegral.density f (θ : 𝕋) β := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hc := summability_of_weighted hρ hf1
  filter_upwards [RegularChordRemainder.ae_radialChord_log_split hρ hf1 hs hr θ] with β hβ
  rw [contour_chord, Complex.real_smul, actual_contour_derivative hc.1 hc.2 hr β,
    hβ, RegularLogRemainderIntegral.linear_reconstruction hρ hf1,
    RegularLogRemainderIntegral.remainder_reconstruction hρ hf hs]
  unfold RegularLogSeriesVelocity.totalDensity RegularLogSeriesVelocity.density
    RegularLogSeriesVelocity.kernel RegularLogRemainderIntegral.density
    RegularLogRemainderIntegral.linearKernel RegularLogRemainderIntegral.remainderKernel
  simp only [boundaryModeDerivative, CircularLogFourier.fourier_coe_source,
    Int.cast_one, mul_one]
  ring

theorem integral_density_expansion {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    (∫ β in (0 : ℝ)..2 * Real.pi,
      Real.log ‖RadialDomain.contour (profile f) θ - RadialDomain.contour (profile f) β‖ •
        deriv (RadialDomain.contour (profile f)) β) =
      (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) * boundaryModeDerivative 1 β) +
        (∫ β in (0 : ℝ)..2 * Real.pi, RegularLogSeriesVelocity.totalDensity f θ β) +
          (∫ β in (0 : ℝ)..2 * Real.pi, RegularLogRemainderIntegral.density f (θ : 𝕋) β) := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hbase := integrable_velocity_test 1 θ
  have hlin := (RegularLogSeriesVelocity.combined_first_order_kernel hρ hf1 1 θ).1
  have hn := RegularLogRemainderIntegral.intervalIntegrable_density hρ hf1 (θ : 𝕋)
  calc
    _ = ∫ β in (0 : ℝ)..2 * Real.pi,
        ((CircularLogFourier.L0 (θ - β) : ℂ) * boundaryModeDerivative 1 β +
          RegularLogSeriesVelocity.totalDensity f θ β) +
            RegularLogRemainderIntegral.density f (θ : 𝕋) β := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_density_expansion hρ hf hs hr θ] with β hβ
      exact fun _ => hβ
    _ = _ := by rw [intervalIntegral.integral_add (hbase.add hlin) hn,
      intervalIntegral.integral_add hbase hlin]

theorem canonical_self_velocity {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    Euler.canonicalVelocity ((RadialDomain.domain (profile f)).indicator (fun _ => ε / Real.pi))
        (RadialDomain.contour (profile f) θ) =
      Complex.I * (ε : ℂ) * boundaryMode 1 θ + RegularLogSeriesVelocity.totalVelocity ε f θ +
        RegularLogRemainderIntegral.velocity ε f (θ : 𝕋) := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hR := profile_regularity hρ hf1 hs
  have hU := SingularContour.canonicalVelocity_patch_eq_boundary_source ε hR.1 hR.2.1 hR.2.2 θ
  rw [hU.2.2, integral_density_expansion hρ hf hs hr θ, smul_add, smul_add]
  have hdisk := first_linear_velocity_frequency ε 1 θ
  simp only [Int.sign_one, Int.cast_one, mul_one] at hdisk
  rw [neg_div] at hdisk
  rw [hdisk]
  simp only [RegularLogSeriesVelocity.totalVelocity, RegularLogRemainderIntegral.velocity,
    neg_div, boundaryMode, Int.cast_one, mul_one]

theorem canonical_remainder_eq_reconstruct {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    Euler.canonicalVelocity ((RadialDomain.domain (profile f)).indicator (fun _ => ε / Real.pi))
        (RadialDomain.contour (profile f) θ) - Complex.I * (ε : ℂ) * boundaryMode 1 θ -
          RegularLogSeriesVelocity.totalVelocity ε f θ =
      FourierReconstruction.reconstruct (RegularLogRemainderVelocity.velocityCoefficients ε f) (θ : 𝕋) := by
  rw [canonical_self_velocity hρ hf hs hr ε θ,
    RegularLogRemainderIntegral.velocity_eq_reconstruct hρ hf hs ε]
  abel

theorem canonical_remainder_norm_le {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    ‖Euler.canonicalVelocity ((RadialDomain.domain (profile f)).indicator (fun _ => ε / Real.pi))
        (RadialDomain.contour (profile f) θ) - Complex.I * (ε : ℂ) * boundaryMode 1 θ -
          RegularLogSeriesVelocity.totalVelocity ε f θ‖ ≤
      8 * |ε| * wienerNorm ρ 1 f ^ 2 := by
  rw [canonical_remainder_eq_reconstruct hρ hf hs hr ε θ]
  have hV := RegularLogRemainderVelocity.velocity_bounds hρ hf hs ε
  have h0 : Summable (fun m => ‖RegularLogRemainderVelocity.velocityCoefficients ε f m‖) :=
    hV.1.of_nonneg_of_le (fun m => norm_nonneg _) (fun m =>
      le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 0 m))
  have hb := Summable.tsum_le_tsum (fun m =>
    le_mul_of_one_le_left (norm_nonneg (RegularLogRemainderVelocity.velocityCoefficients ε f m))
      (WienerProjections.one_le_weight hρ 0 m)) h0 hV.1
  exact (FourierReconstruction.norm_apply_le h0 (θ : 𝕋)).trans (hb.trans hV.2.2.1)

end EulerLean.Patch.RadialSelfVelocityExpansion
