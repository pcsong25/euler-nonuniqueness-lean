import EulerLean.Patch.RegularLogRemainderVelocity
import Mathlib.Tactic

/-!
# Actual three-term regular-log velocity integral

Source PDF p.84. This reconstructs the literal arrays from the norm module
as their actual continuous two-angle functions. The beta factor reconstructs
to the genuine derivative of the product exp(I*beta) * graph(beta), using the
proved Fourier-series derivative. No tangent or logarithm is supplied as an
input oracle. Actual absolute series summability precedes each reconstructed
sum, scalar multiplication and convolution product.

The literal density is exactly the THREE terms
`LambdaR * I*exp(I*beta) + Lambda1 * deltaZ' + LambdaR * deltaZ'`.
Each term is proved absolutely interval-integrable before combination.
The actual 0..2*pi row formula, with physical factor -epsilon/pi, identifies
the integral with the reconstructed velocity coefficients at EVERY circle
point. Genuine coefficient summability then recovers its ACTUAL Fourier
coefficients and the W0/W1 bounds 8|epsilon|E1^2 and 12|epsilon|E1*E2.

These are the convergent regular-log coefficient functions. Their equality
with the physical real radial chord logarithm is the separate
`RegularChordRemainder` bridge; no chord identity is assumed here. Full radial
projection, low-mode/area reduction, remainder differences, contour Frechet
linearization and contour evolution remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.RegularLogRemainderIntegral
open Set Filter MeasureTheory Complex CircularMultiplier WienerConvolution WienerDividedDifference
open WienerDividedDifferenceFunctions WienerLogSeries WienerLogDifference FourierAngularDerivative
open RegularLogRemainderVelocity
open scoped Topology Interval
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "P" => ℤ × ℤ

def linearKernel (f : ℤ → ℂ) (x : 𝕋 × 𝕋) : ℂ := (1 / 2 : ℂ) *
  (TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x +
    TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x)
def remainderKernel (f : ℤ → ℂ) (x : 𝕋 × 𝕋) : ℂ := (1 / 2 : ℂ) *
  (TwoAngleFourierReconstruction.reconstruct (logRemainder (plusCoefficients f)) x +
    TwoAngleFourierReconstruction.reconstruct (logRemainder (minusCoefficients f)) x)
def density (f : ℤ → ℂ) (θ : 𝕋) (β : ℝ) : ℂ :=
  remainderKernel f ((θ : 𝕋), (β : 𝕋)) * (Complex.I * Complex.exp (Complex.I * β)) +
    linearKernel f ((θ : 𝕋), (β : 𝕋)) * deriv (CircularLogSeriesVelocity.perturbation f) β +
    remainderKernel f ((θ : 𝕋), (β : 𝕋)) * deriv (CircularLogSeriesVelocity.perturbation f) β

theorem norm_summable_add {G : Type*} {F H : G → ℂ}
    (hF : Summable (fun p => ‖F p‖)) (hH : Summable (fun p => ‖H p‖)) :
    Summable (fun p => ‖(F + H) p‖) :=
  (hF.add hH).of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_add_le (F p) (H p))

theorem norm_summable_smul {G : Type*} (c : ℂ) {F : G → ℂ}
    (hF : Summable (fun p => ‖F p‖)) : Summable (fun p => ‖(c • F) p‖) := by
  simpa only [Pi.smul_apply, norm_smul] using hF.mul_left ‖c‖

theorem reconstruct_half {F H : P → ℂ}
    (hF : Summable (fun p => ‖F p‖)) (hH : Summable (fun p => ‖H p‖)) (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct ((1 / 2 : ℂ) • (F + H)) x =
      (1 / 2 : ℂ) * (TwoAngleFourierReconstruction.reconstruct F x +
        TwoAngleFourierReconstruction.reconstruct H x) := by
  rw [TwoAngleFourierReconstruction.reconstruct_smul (norm_summable_add hF hH),
    TwoAngleFourierReconstruction.reconstruct_add hF hH]
  rfl

theorem linear_reconstruction {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct (linear f) x = linearKernel f x :=
  reconstruct_half (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 (plus_bound ρ 0 f hf).1)
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 (minus_bound ρ 0 f hf).1) x

theorem remainder_reconstruction {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2)
    (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct (remainder f) x = remainderKernel f x := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hP := log_pair_bounds hρ (plus_bound ρ 1 f hf).1 ((plus_bound ρ 0 f hf1).2.trans hsmall)
  have hM := log_pair_bounds hρ (minus_bound ρ 1 f hf).1 ((minus_bound ρ 0 f hf1).2.trans hsmall)
  exact reconstruct_half (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hP.1)
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hM.1) x

theorem tangent_reconstruction {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (θ : 𝕋) (β : ℝ) :
    TwoAngleFourierReconstruction.reconstruct (tangent f) ((θ : 𝕋), (β : 𝕋)) =
      Complex.I * angular f β + angular (derivativeCoefficients f) β := by
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf
  have hd := summable_derivativeCoefficients hc.2
  have hi := norm_summable_smul Complex.I hc.1
  have heq : tangentCoefficients f = Complex.I • f + derivativeCoefficients f := rfl
  have hq : Summable (fun m => ‖tangentCoefficients f m‖) := by
    rw [heq]
    exact norm_summable_add hi hd
  rw [tangent, reconstruct_secondAxis hq, heq, FourierReconstruction.reconstruct_add hi hd,
    FourierReconstruction.reconstruct_smul hc.1]
  rfl

theorem actual_tangent {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (θ : 𝕋) (β : ℝ) :
    TwoAngleFourierReconstruction.reconstruct (tangent f) ((θ : 𝕋), (β : 𝕋)) * fourier 1 (β : 𝕋) =
      deriv (CircularLogSeriesVelocity.perturbation f) β := by
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf
  rw [tangent_reconstruction hρ hf θ β, (CircularLogSeriesVelocity.hasDerivAt_perturbation hc.1 hc.2 β).deriv]
  simp only [LogKernelConvolution.boundaryModeDerivative, LogKernelConvolution.boundaryMode,
    CircularLogFourier.fourier_coe_source, Int.cast_one, mul_one]
  ring

theorem three_term_reconstruction {R L Q : P → ℂ}
    (hR : Summable (fun p => ‖R p‖)) (hL : Summable (fun p => ‖L p‖))
    (hQ : Summable (fun p => ‖Q p‖)) (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct (Complex.I • R + convolution L Q + convolution R Q) x =
      Complex.I * TwoAngleFourierReconstruction.reconstruct R x +
        TwoAngleFourierReconstruction.reconstruct L x * TwoAngleFourierReconstruction.reconstruct Q x +
        TwoAngleFourierReconstruction.reconstruct R x * TwoAngleFourierReconstruction.reconstruct Q x := by
  have hI := norm_summable_smul Complex.I hR
  have hLQ := (TwoAngleFourierReconstruction.summable_norm_convolution hL hQ).1
  have hRQ := (TwoAngleFourierReconstruction.summable_norm_convolution hR hQ).1
  rw [TwoAngleFourierReconstruction.reconstruct_add (norm_summable_add hI hLQ) hRQ,
    TwoAngleFourierReconstruction.reconstruct_add hI hLQ,
    TwoAngleFourierReconstruction.reconstruct_smul hR,
    TwoAngleFourierReconstruction.reconstruct_convolution hL hQ,
    TwoAngleFourierReconstruction.reconstruct_convolution hR hQ]
  rfl

def velocity (ε : ℝ) (f : ℤ → ℂ) (θ : 𝕋) : ℂ :=
  (-ε / Real.pi : ℝ) • (∫ β in (0 : ℝ)..2 * Real.pi, density f θ β)

theorem density_eq_row {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2)
    (θ : 𝕋) (β : ℝ) : density f θ β =
      TwoAngleFourierReconstruction.reconstruct (nonlinearArray f) (θ, (β : 𝕋)) * fourier 1 (β : 𝕋) := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hR := (remainder_bounds hρ hf hsmall).1
  have hL := (linear_bound ρ 0 hf1).1
  have hQ := (tangent_bound ρ 0 hf1).1
  rw [nonlinearArray, three_term_reconstruction
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hR)
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hL)
    (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hQ)]
  simp only [linear_reconstruction hρ hf1, remainder_reconstruction hρ hf hsmall]
  unfold density
  rw [← actual_tangent hρ hf1 θ β]
  have he : fourier 1 (β : 𝕋) = Complex.exp (Complex.I * β) := by
    simp only [CircularLogFourier.fourier_coe_source, Int.cast_one, mul_one]
  rw [← he]
  ring

theorem continuous_kernels (f : ℤ → ℂ) (θ : 𝕋) :
    Continuous (fun β : ℝ => linearKernel f (θ, (β : 𝕋))) ∧
      Continuous (fun β : ℝ => remainderKernel f (θ, (β : 𝕋))) := by
  have hm : Continuous (fun β : ℝ => (θ, (β : 𝕋))) :=
    continuous_const.prodMk (AddCircle.continuous_mk' (2 * Real.pi))
  exact ⟨(((TwoAngleFourierReconstruction.reconstruct (plusCoefficients f)).continuous.comp hm).add
      ((TwoAngleFourierReconstruction.reconstruct (minusCoefficients f)).continuous.comp hm)).const_mul _,
    (((TwoAngleFourierReconstruction.reconstruct (logRemainder (plusCoefficients f))).continuous.comp hm).add
      ((TwoAngleFourierReconstruction.reconstruct (logRemainder (minusCoefficients f))).continuous.comp hm)).const_mul _⟩

theorem continuous_actual_tangent {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) :
    Continuous (deriv (CircularLogSeriesVelocity.perturbation f)) := by
  have heq : deriv (CircularLogSeriesVelocity.perturbation f) = fun β : ℝ =>
      TwoAngleFourierReconstruction.reconstruct (tangent f) (0, (β : 𝕋)) * fourier 1 (β : 𝕋) :=
    funext (fun β => (actual_tangent hρ hf 0 β).symm)
  rw [heq]
  have hm : Continuous (fun β : ℝ => ((0 : 𝕋), (β : 𝕋))) :=
    continuous_const.prodMk (AddCircle.continuous_mk' (2 * Real.pi))
  exact ((TwoAngleFourierReconstruction.reconstruct (tangent f)).continuous.comp hm).mul
    ((fourier 1).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi)))

theorem intervalIntegrable_components {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (θ : 𝕋) :
    IntervalIntegrable (fun β : ℝ => remainderKernel f (θ, (β : 𝕋)) *
      (Complex.I * Complex.exp (Complex.I * β))) volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (fun β : ℝ => linearKernel f (θ, (β : 𝕋)) *
        deriv (CircularLogSeriesVelocity.perturbation f) β) volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (fun β : ℝ => remainderKernel f (θ, (β : 𝕋)) *
        deriv (CircularLogSeriesVelocity.perturbation f) β) volume 0 (2 * Real.pi) := by
  have hK := continuous_kernels f θ
  have hT := continuous_actual_tangent hρ hf
  have hC : Continuous (fun β : ℝ => Complex.I * Complex.exp (Complex.I * β)) := by fun_prop
  exact ⟨(hK.2.mul hC).intervalIntegrable _ _, (hK.1.mul hT).intervalIntegrable _ _,
    (hK.2.mul hT).intervalIntegrable _ _⟩

theorem intervalIntegrable_density {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (θ : 𝕋) :
    IntervalIntegrable (density f θ) volume 0 (2 * Real.pi) := by
  have hc := intervalIntegrable_components hρ hf θ
  exact (hc.1.add hc.2.1).add hc.2.2

theorem integral_density {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2) (θ : 𝕋) :
    (∫ β in (0 : ℝ)..2 * Real.pi, density f θ β) =
      FourierReconstruction.reconstruct (TwoAngleVelocityRow.coefficients (nonlinearArray f)) θ := by
  have hN := (weighted_bounds hρ hf hsmall).1
  calc
    _ = ∫ β in (0 : ℝ)..2 * Real.pi,
        TwoAngleFourierReconstruction.reconstruct (nonlinearArray f) (θ, (β : 𝕋)) * fourier 1 (β : 𝕋) := by
      apply intervalIntegral.integral_congr
      intro β _
      exact density_eq_row hρ hf hsmall θ β
    _ = _ := TwoAngleVelocityRow.interval_row_eq_reconstruct
      (TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hN) θ


theorem velocity_eq_reconstruct {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2) (ε : ℝ) :
    velocity ε f = (FourierReconstruction.reconstruct (velocityCoefficients ε f) : 𝕋 → ℂ) := by
  have hN := (weighted_bounds hρ hf hsmall).1
  have hrow := (TwoAngleVelocityRow.coefficients_weighted_bound hρ 0 hN).1
  have hsrow : Summable (fun m => ‖TwoAngleVelocityRow.coefficients (nonlinearArray f) m‖) :=
    hrow.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 0 m))
  funext θ
  rw [velocity, integral_density hρ hf hsmall θ, velocityCoefficients,
    FourierReconstruction.reconstruct_smul hsrow]
  simp only [ContinuousMap.smul_apply, Complex.real_smul, smul_eq_mul]

theorem fourierCoeff_velocity {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2)
    (ε : ℝ) (m : ℤ) : fourierCoeff (velocity ε f) m = velocityCoefficients ε f m := by
  have hw := (velocity_bounds hρ hf hsmall ε).1
  have hs : Summable (fun n => ‖velocityCoefficients ε f n‖) :=
    hw.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 0 n))
  rw [velocity_eq_reconstruct hρ hf hsmall ε]
  exact FourierReconstruction.fourierCoeff_reconstruct hs m

theorem actual_velocity_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2) (ε : ℝ) :
    Summable (fun m => weight ρ 0 m * ‖fourierCoeff (velocity ε f) m‖) ∧
      Summable (fun m => weight ρ 1 m * ‖fourierCoeff (velocity ε f) m‖) ∧
      wienerNorm ρ 0 (fourierCoeff (velocity ε f)) ≤ 8 * |ε| * wienerNorm ρ 1 f ^ 2 ∧
      wienerNorm ρ 1 (fourierCoeff (velocity ε f)) ≤ 12 * |ε| * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have heq : fourierCoeff (velocity ε f) = velocityCoefficients ε f :=
    funext (fourierCoeff_velocity hρ hf hsmall ε)
  rw [heq]
  exact velocity_bounds hρ hf hsmall ε

end EulerLean.Patch.RegularLogRemainderIntegral
