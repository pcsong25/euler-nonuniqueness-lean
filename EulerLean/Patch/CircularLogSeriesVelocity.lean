import EulerLean.Patch.LogKernelConvolution
import EulerLean.Patch.FourierAngularDerivative
import EulerLean.Patch.WienerProjections
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual full-series L0 contribution to the circular velocity

Source PDF p.83. The boundary perturbation is the actual function
exp(i beta)*angular(f)(beta). Its C1 certificate and tangent series come
from genuine Fourier summability and the primary product rule. The
uniformly summable tangent norm budget precedes multiplication by L0.

The actual logarithmic tangent row is integrable before the dominated
sum/integral interchange. The already proved monomial convolution then
identifies the entire L0 contribution, including its zero m=-1 term.
This is one full linear contribution, not a Frechet linearization of the
whole contour map, a regular-log contribution or a contour PDE claim.
-/

noncomputable section
namespace EulerLean.Patch.CircularLogSeriesVelocity
open Set Filter MeasureTheory Complex LogKernelConvolution FourierAngularDerivative
open scoped Topology Interval

def perturbation (f : ℤ → ℂ) (β : ℝ) : ℂ := boundaryMode 1 β * angular f β
def tangentTerm (f : ℤ → ℂ) (m : ℤ) (β : ℝ) : ℂ := f m * boundaryModeDerivative (m + 1) β
def normBudget (f : ℤ → ℂ) (m : ℤ) : ℝ := (1 + |(m : ℝ)|) * ‖f m‖
def velocity (ε : ℝ) (f : ℤ → ℂ) (θ : ℝ) : ℂ := (-ε / Real.pi : ℝ) •
  (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) * deriv (perturbation f) β)

theorem hasSum_modes {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (β : ℝ) :
    HasSum (fun m => f m * boundaryMode m β) (angular f β) := by
  simpa only [angular, boundaryMode, CircularLogFourier.fourier_coe_source] using
    FourierReconstruction.hasSum_apply hf (β : AddCircle (2 * Real.pi))

theorem hasDerivAt_perturbation {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (β : ℝ) :
    HasDerivAt (perturbation f)
      (boundaryModeDerivative 1 β * angular f β + boundaryMode 1 β * angular (derivativeCoefficients f) β) β :=
  (hasDerivAt_boundaryMode 1 β).mul (hasDerivAt_angular hf hdf β)

theorem contDiff_perturbation {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) : ContDiff ℝ 1 (perturbation f) := by
  have hmode : ContDiff ℝ 1 (boundaryMode 1) := by
    change ContDiff ℝ 1 (fun β : ℝ => boundaryMode 1 β)
    have hr : ContDiff ℝ 1 (fun β : ℝ => (β : ℂ)) := Complex.ofRealCLM.contDiff
    have hi : ContDiff ℝ 1 (fun β : ℝ => (Complex.I * (1 : ℂ)) * (β : ℂ)) :=
      contDiff_const.mul hr
    simpa only [boundaryMode, Int.cast_one, Function.comp_def] using Complex.contDiff_exp.comp hi
  exact hmode.mul (contDiff_one_angular hf hdf)

theorem tangent_series {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (β : ℝ) :
    HasSum (fun m => tangentTerm f m β) (deriv (perturbation f) β) := by
  rw [(hasDerivAt_perturbation hf hdf β).deriv]
  have hs := ((hasSum_modes hf β).const_smul (boundaryModeDerivative 1 β)).add
    ((hasSum_modes (summable_derivativeCoefficients hdf) β).const_smul (boundaryMode 1 β))
  convert! hs using 1
  funext m
  simp only [smul_eq_mul]
  have he := boundaryMode_shift m β
  simp only [boundaryMode] at he
  simp only [tangentTerm, boundaryModeDerivative, derivativeCoefficients, boundaryMode]
  rw [he]
  push_cast
  simp only [mul_one]
  ring

theorem norm_boundaryMode (n : ℤ) (β : ℝ) : ‖boundaryMode n β‖ = 1 := by
  simpa only [boundaryMode, Complex.ofReal_intCast] using norm_character_exp n β

theorem norm_boundaryModeDerivative (n : ℤ) (β : ℝ) :
    ‖boundaryModeDerivative n β‖ = |(n : ℝ)| := by
  change ‖Complex.I * (n : ℂ) * boundaryMode n β‖ = _
  simp only [norm_mul, Complex.norm_I, one_mul, norm_boundaryMode, mul_one, Complex.norm_intCast]

theorem tangent_norm_le (f : ℤ → ℂ) (m : ℤ) (β : ℝ) :
    ‖tangentTerm f m β‖ ≤ normBudget f m := by
  have ha : |((m + 1 : ℤ) : ℝ)| ≤ 1 + |(m : ℝ)| := by
    simpa only [Int.cast_add, Int.cast_one, abs_one, add_comm] using abs_add_le (m : ℝ) 1
  rw [tangentTerm, norm_mul, norm_boundaryModeDerivative]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_eq (by unfold normBudget; ring)

theorem summable_normBudget {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) : Summable (normBudget f) := by
  change Summable (fun m : ℤ => normBudget f m)
  simpa only [normBudget, add_mul, one_mul] using hf.add hdf

theorem summable_norm_tangent {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (β : ℝ) :
    Summable (fun m => ‖tangentTerm f m β‖) :=
  (summable_normBudget hf hdf).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => tangent_norm_le f m β)

theorem norm_deriv_perturbation_le {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (β : ℝ) :
    ‖deriv (perturbation f) β‖ ≤ ∑' m, normBudget f m := by
  rw [← (tangent_series hf hdf β).tsum_eq]
  exact (norm_tsum_le_tsum_norm (summable_norm_tangent hf hdf β)).trans
    (Summable.tsum_le_tsum (fun m => tangent_norm_le f m β)
      (summable_norm_tangent hf hdf β) (summable_normBudget hf hdf))

theorem intervalIntegrable_L0 (θ : ℝ) :
    IntervalIntegrable (fun β => (CircularLogFourier.L0 (θ - β) : ℂ)) volume 0 (2 * Real.pi) := by
  simpa only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] using
    (angular_shifted_test 0 θ).1

theorem intervalIntegrable_log_tangent {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (θ : ℝ) :
    IntervalIntegrable (fun β => (CircularLogFourier.L0 (θ - β) : ℂ) * deriv (perturbation f) β)
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_L0 θ).mul_continuousOn (contDiff_perturbation hf hdf).continuous_deriv_one.continuousOn

theorem intervalIntegrable_log_term (f : ℤ → ℂ) (m : ℤ) (θ : ℝ) :
    IntervalIntegrable (fun β => (CircularLogFourier.L0 (θ - β) : ℂ) * tangentTerm f m β)
      volume 0 (2 * Real.pi) := by
  apply ((integrable_velocity_test (m + 1) θ).const_mul (f m)).congr
  intro β _
  unfold tangentTerm
  ring

theorem hasSum_log_integrals {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (θ : ℝ) :
    HasSum (fun m => ∫ β in (0 : ℝ)..2 * Real.pi,
      (CircularLogFourier.L0 (θ - β) : ℂ) * tangentTerm f m β)
      (∫ β in (0 : ℝ)..2 * Real.pi,
        (CircularLogFourier.L0 (θ - β) : ℂ) * deriv (perturbation f) β) := by
  let bound : ℤ → ℝ → ℝ := fun m β => |CircularLogFourier.L0 (θ - β)| * normBudget f m
  have hbudget := summable_normBudget hf hdf
  have hm (m : ℤ) : AEStronglyMeasurable
      (fun β => (CircularLogFourier.L0 (θ - β) : ℂ) * tangentTerm f m β)
        (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) := by
    simpa only [uIoc_of_le Real.two_pi_pos.le] using
      (intervalIntegrable_log_term f m θ).aestronglyMeasurable
  have hb (m : ℤ) : ∀ᵐ β : ℝ ∂volume, β ∈ Ι (0 : ℝ) (2 * Real.pi) →
      ‖(CircularLogFourier.L0 (θ - β) : ℂ) * tangentTerm f m β‖ ≤ bound m β := by
    filter_upwards [] with β _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (tangent_norm_le f m β) (abs_nonneg _)
  have hbs : ∀ᵐ β : ℝ ∂volume, β ∈ Ι (0 : ℝ) (2 * Real.pi) →
      Summable (fun m => bound m β) :=
    Eventually.of_forall (fun β _ => hbudget.mul_left |CircularLogFourier.L0 (θ - β)|)
  have hbi : IntervalIntegrable (fun β => ∑' m, bound m β) volume 0 (2 * Real.pi) := by
    have hi : IntervalIntegrable (fun β => |CircularLogFourier.L0 (θ - β)|) volume 0 (2 * Real.pi) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (intervalIntegrable_L0 θ).norm
    simpa only [bound, hbudget.tsum_mul_left] using hi.mul_const (∑' m, normBudget f m)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence bound hm hb hbs hbi
  filter_upwards [] with β _
  simpa only [smul_eq_mul] using (tangent_series hf hdf β).const_smul
    (CircularLogFourier.L0 (θ - β) : ℂ)

def velocityTerm (ε : ℝ) (f : ℤ → ℂ) (m : ℤ) (θ : ℝ) : ℂ :=
  Complex.I * (ε : ℂ) * ((m + 1).sign : ℂ) * f m * boundaryMode (m + 1) θ

theorem norm_sign_le (n : ℤ) : ‖(n.sign : ℂ)‖ ≤ 1 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [Int.sign_eq_neg_one_of_neg hn]
    norm_num
  · norm_num
  · rw [Int.sign_eq_one_of_pos hn]
    norm_num

theorem summable_norm_velocityTerm {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (ε θ : ℝ) :
    Summable (fun m => ‖velocityTerm ε f m θ‖) := by
  apply (hf.mul_left |ε|).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro m
  simp only [velocityTerm, norm_mul, Complex.norm_I, one_mul, norm_boundaryMode, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hb := mul_le_mul_of_nonneg_left (norm_sign_le (m + 1)) (abs_nonneg ε)
  simpa only [mul_one] using mul_le_mul_of_nonneg_right hb (norm_nonneg (f m))

theorem integral_tangentTerm (f : ℤ → ℂ) (m : ℤ) (θ : ℝ) :
    (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) * tangentTerm f m β) =
      f m * (∫ β in (0 : ℝ)..2 * Real.pi,
        (CircularLogFourier.L0 (θ - β) : ℂ) * boundaryModeDerivative (m + 1) β) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro β _
  unfold tangentTerm
  ring

theorem velocity_term_eq (ε : ℝ) (f : ℤ → ℂ) (m : ℤ) (θ : ℝ) :
    (-ε / Real.pi : ℝ) • (∫ β in (0 : ℝ)..2 * Real.pi,
      (CircularLogFourier.L0 (θ - β) : ℂ) * tangentTerm f m β) = velocityTerm ε f m θ := by
  rw [integral_tangentTerm]
  have he (a b : ℂ) : (-ε / Real.pi : ℝ) • (a * b) = a * ((-ε / Real.pi : ℝ) • b) := by
    simp only [Complex.real_smul]
    ring
  rw [he, first_linear_velocity_frequency ε (m + 1) θ]
  unfold velocityTerm boundaryMode
  ring

theorem hasSum_velocity {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (ε θ : ℝ) :
    HasSum (fun m => velocityTerm ε f m θ) (velocity ε f θ) := by
  have hs := (hasSum_log_integrals hf hdf θ).const_smul (-ε / Real.pi : ℝ)
  simpa only [velocity_term_eq, velocity] using hs

theorem first_linear_velocity_series {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (ε θ : ℝ) :
    IntervalIntegrable (fun β => (CircularLogFourier.L0 (θ - β) : ℂ) * deriv (perturbation f) β)
        volume 0 (2 * Real.pi) ∧
      Summable (fun m => ‖velocityTerm ε f m θ‖) ∧
      velocity ε f θ = ∑' m, Complex.I * (ε : ℂ) * ((m + 1).sign : ℂ) * f m *
        Complex.exp (Complex.I * (m + 1) * θ) := by
  refine ⟨intervalIntegrable_log_tangent hf hdf θ, summable_norm_velocityTerm hf ε θ, ?_⟩
  simpa only [velocityTerm, boundaryMode, Int.cast_add, Int.cast_one] using
    (hasSum_velocity hf hdf ε θ).tsum_eq.symm

theorem velocityTerm_minus_one (ε : ℝ) (f : ℤ → ℂ) (θ : ℝ) : velocityTerm ε f (-1) θ = 0 := by
  simp only [velocityTerm, neg_add_cancel, Int.sign_zero, Int.cast_zero, mul_zero, zero_mul]

theorem summability_of_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) :
    Summable (fun m => ‖f m‖) ∧ Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖) := by
  have hb (m : ℤ) : 1 + |(m : ℝ)| ≤ CircularMultiplier.weight ρ 1 m := by
    unfold CircularMultiplier.weight
    rw [pow_one]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg hρ (abs_nonneg _)))
  refine ⟨hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m)), ?_⟩
  apply hf.of_nonneg_of_le (fun _ => by positivity)
  intro m
  exact mul_le_mul_of_nonneg_right (by linarith only [hb m] : |(m : ℝ)| ≤ CircularMultiplier.weight ρ 1 m)
    (norm_nonneg _)

theorem first_linear_velocity_series_of_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) (ε θ : ℝ) :
    IntervalIntegrable (fun β => (CircularLogFourier.L0 (θ - β) : ℂ) * deriv (perturbation f) β)
        volume 0 (2 * Real.pi) ∧
      Summable (fun m => ‖velocityTerm ε f m θ‖) ∧
      velocity ε f θ = ∑' m, Complex.I * (ε : ℂ) * ((m + 1).sign : ℂ) * f m *
        Complex.exp (Complex.I * (m + 1) * θ) :=
  first_linear_velocity_series (summability_of_weighted hρ hf).1 (summability_of_weighted hρ hf).2 ε θ

end EulerLean.Patch.CircularLogSeriesVelocity
