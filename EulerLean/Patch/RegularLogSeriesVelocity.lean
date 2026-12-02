import EulerLean.Patch.RegularLogLinearCoefficient
import EulerLean.Patch.TwoAngleVelocityRow
import EulerLean.Patch.CircularLogSeriesVelocity

/-!
# Actual regular-log first-order velocity row

Source PDF p.83. The first-order regular kernel is the actual continuous
function (T-plus+T-minus)/2. Genuine pair summability is derived from the
source W1 input. Each beta row and their literal i*exp(i beta) combination
are integrable before integration is combined or evaluated.

Actual two-angle row extraction and the proved coefficient cancellation
give exactly -i*epsilon*f(-1) for EVERY observation angle, with the literal
0..2*pi, one-half and -epsilon/pi factors. Combining with the actual full
L0 row gives the displayed complex first-order kernel contribution.
No Frechet derivative of the full contour map, contour PDE or evolution
is assumed or asserted by this calculation.
-/

noncomputable section
namespace EulerLean.Patch.RegularLogSeriesVelocity
open Set Filter MeasureTheory Complex WienerDividedDifference WienerConvolution
open RegularLogLinearCoefficient
open scoped Topology Interval
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def combined (f : ℤ → ℂ) : ℤ × ℤ → ℂ := plusCoefficients f + minusCoefficients f
def kernel (f : ℤ → ℂ) (x : 𝕋 × 𝕋) : ℂ := (1 / 2 : ℂ) *
  (TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x +
    TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x)
def density (f : ℤ → ℂ) (θ β : ℝ) : ℂ :=
  kernel f ((θ : 𝕋), (β : 𝕋)) * (Complex.I * fourier 1 (β : 𝕋))
def velocity (ε : ℝ) (f : ℤ → ℂ) (θ : ℝ) : ℂ :=
  (-ε / Real.pi : ℝ) • (∫ β in (0 : ℝ)..2 * Real.pi, density f θ β)

theorem weighted_pair_summability (ρ : ℝ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) :
    Summable (fun p => pairWeight ρ 0 p * ‖plusCoefficients f p‖) ∧
      Summable (fun p => pairWeight ρ 0 p * ‖minusCoefficients f p‖) ∧
        Summable (fun p => pairWeight ρ 0 p * ‖combined f p‖) := by
  have hp := (plus_bound ρ 0 f hf).1
  have hm := (minus_bound ρ 0 f hf).1
  refine ⟨hp, hm, (hp.add hm).of_nonneg_of_le
    (fun p => mul_nonneg (pairWeight_pos ρ 0 p).le (norm_nonneg _)) ?_⟩
  intro p
  exact (mul_le_mul_of_nonneg_left (norm_add_le (plusCoefficients f p) (minusCoefficients f p))
    (pairWeight_pos ρ 0 p).le).trans_eq (by ring)

theorem pair_summability {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) :
    Summable (fun p => ‖plusCoefficients f p‖) ∧
      Summable (fun p => ‖minusCoefficients f p‖) ∧ Summable (fun p => ‖combined f p‖) := by
  have h := weighted_pair_summability ρ hf
  exact ⟨TwoAngleFourierReconstruction.summable_of_weighted hρ 0 h.1,
    TwoAngleFourierReconstruction.summable_of_weighted hρ 0 h.2.1,
    TwoAngleFourierReconstruction.summable_of_weighted hρ 0 h.2.2⟩

theorem intervalIntegrable_density (f : ℤ → ℂ) (θ : ℝ) :
    IntervalIntegrable (density f θ) volume 0 (2 * Real.pi) := by
  have hp := TwoAngleVelocityRow.intervalIntegrable_row (plusCoefficients f) (θ : 𝕋)
  have hm := TwoAngleVelocityRow.intervalIntegrable_row (minusCoefficients f) (θ : 𝕋)
  apply ((hp.add hm).const_mul (Complex.I / 2)).congr
  intro β _
  unfold density kernel
  ring

theorem density_eq_combined {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) (θ β : ℝ) :
    density f θ β = (Complex.I / 2) *
      (TwoAngleFourierReconstruction.reconstruct (combined f) ((θ : 𝕋), (β : 𝕋)) *
        fourier 1 (β : 𝕋)) := by
  rw [combined, TwoAngleFourierReconstruction.reconstruct_add
    (pair_summability hρ hf).1 (pair_summability hρ hf).2.1]
  simp only [density, kernel, ContinuousMap.add_apply]
  ring

theorem extracted_coefficients (f : ℤ → ℂ) :
    TwoAngleVelocityRow.coefficients (combined f) = Pi.single 0 ((2 * Real.pi : ℂ) * f (-1)) := by
  classical
  funext m
  change (2 * Real.pi : ℂ) * row f m = _
  rw [row_eq]
  by_cases hm : m = 0
  · simp only [hm, if_true, Pi.single_eq_same]
  · rw [if_neg hm, Pi.single_eq_of_ne hm, mul_zero]

theorem reconstruct_zero_single (c : ℂ) (θ : 𝕋) :
    FourierReconstruction.reconstruct (Pi.single 0 c) θ = c := by
  classical
  rw [FourierReconstruction.reconstruct, tsum_eq_single 0]
  · simp only [Pi.single_eq_same, ContinuousMap.smul_apply, smul_eq_mul, fourier_zero, mul_one]
  · intro m hm
    rw [Pi.single_eq_of_ne hm, zero_smul]

theorem integral_density {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) (θ : ℝ) :
    (∫ β in (0 : ℝ)..2 * Real.pi, density f θ β) =
      (2 * Real.pi : ℝ) • (Complex.I / 2 * ∑' a : ℤ, row f a) := by
  have hi := intervalIntegrable_density f θ
  have hp := pair_summability hρ hf
  have heq : density f θ = fun β : ℝ => (Complex.I / 2) *
      (TwoAngleFourierReconstruction.reconstruct (combined f) ((θ : 𝕋), (β : 𝕋)) *
        fourier 1 (β : 𝕋)) := funext (density_eq_combined hρ hf θ)
  rw [heq, intervalIntegral.integral_const_mul,
    TwoAngleVelocityRow.interval_row_eq_reconstruct hp.2.2 (θ : 𝕋),
    extracted_coefficients, reconstruct_zero_single, row_tsum]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem regular_velocity_eq {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) (ε θ : ℝ) :
    IntervalIntegrable (density f θ) volume 0 (2 * Real.pi) ∧
      velocity ε f θ = -Complex.I * (ε : ℂ) * f (-1) := by
  refine ⟨intervalIntegrable_density f θ, ?_⟩
  rw [velocity, integral_density hρ hf θ]
  exact source_normalization ε f

theorem density_coe (f : ℤ → ℂ) (θ β : ℝ) : density f θ β =
    (1 / 2 : ℂ) *
      (TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) ((θ : 𝕋), (β : 𝕋)) +
        TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) ((θ : 𝕋), (β : 𝕋))) *
      (Complex.I * Complex.exp (Complex.I * β)) := by
  simp only [density, kernel, CircularLogFourier.fourier_coe_source, Int.cast_one, mul_one]

def totalDensity (f : ℤ → ℂ) (θ β : ℝ) : ℂ :=
  (CircularLogFourier.L0 (θ - β) : ℂ) * deriv (CircularLogSeriesVelocity.perturbation f) β + density f θ β
def totalVelocity (ε : ℝ) (f : ℤ → ℂ) (θ : ℝ) : ℂ :=
  (-ε / Real.pi : ℝ) • (∫ β in (0 : ℝ)..2 * Real.pi, totalDensity f θ β)

theorem combined_first_order_kernel {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) (ε θ : ℝ) :
    IntervalIntegrable (totalDensity f θ) volume 0 (2 * Real.pi) ∧
      Summable (fun m => ‖CircularLogSeriesVelocity.velocityTerm ε f m θ‖) ∧
      totalVelocity ε f θ =
        (∑' m, Complex.I * (ε : ℂ) * ((m + 1).sign : ℂ) * f m *
          Complex.exp (Complex.I * (m + 1) * θ)) - Complex.I * (ε : ℂ) * f (-1) := by
  have hfirst := CircularLogSeriesVelocity.first_linear_velocity_series_of_weighted hρ hf ε θ
  have hregular := regular_velocity_eq hρ hf ε θ
  have htotal : IntervalIntegrable (totalDensity f θ) volume 0 (2 * Real.pi) := hfirst.1.add hregular.1
  have heq : totalVelocity ε f θ = CircularLogSeriesVelocity.velocity ε f θ + velocity ε f θ := by
    change (-ε / Real.pi : ℝ) • (∫ β in (0 : ℝ)..2 * Real.pi,
      (CircularLogFourier.L0 (θ - β) : ℂ) * deriv (CircularLogSeriesVelocity.perturbation f) β +
        density f θ β) = _
    rw [intervalIntegral.integral_add hfirst.1 hregular.1, smul_add]
    rfl
  refine ⟨htotal, hfirst.2.1, ?_⟩
  rw [heq, hfirst.2.2, hregular.2]
  ring

end EulerLean.Patch.RegularLogSeriesVelocity
