import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual circular logarithmic kernel: integrability and zero mode

Source: PDF page83, L0(theta)=log|exp(I*theta)-1|. Primary circle
integrability includes the genuine logarithmic pole. The period is 2*pi;
probability Haar measure and the displayed coefficient identity explicitly
supply the source factor 1/(2*pi). Actual shifted kernels with |a|<=1
have zero mean, including the boundary value a=1.

No nonzero Fourier coefficient, Abel boundary limit, contour-kernel
linearization or contour evolution is assumed or proved by this slice.
-/

noncomputable section
namespace EulerLean.Patch.CircularLogFourier
open Set Filter MeasureTheory Complex
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def angular (a : ℂ) (θ : ℝ) : ℝ := Real.log ‖Complex.exp (Complex.I * θ) - a‖
def kernel (a : ℂ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  (Real.log ‖fourier 1 x - a‖ : ℝ)

theorem fourier_coe_source (m : ℤ) (θ : ℝ) :
    fourier m (θ : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * m * θ) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem kernel_coe (a : ℂ) (θ : ℝ) :
    kernel a (θ : AddCircle (2 * Real.pi)) = (angular a θ : ℂ) := by
  simp only [kernel, angular, fourier_coe_source, Int.cast_one, mul_one]

theorem intervalIntegrable_angular (a : ℂ) : IntervalIntegrable (angular a) volume 0 (2 * Real.pi) := by
  change IntervalIntegrable (fun θ => Real.log ‖Complex.exp (Complex.I * θ) - a‖) volume 0 (2 * Real.pi)
  simpa [CircleIntegrable, circleMap, mul_comm] using
    (circleIntegrable_log_norm_sub_const (a := a) (c := 0) 1)

theorem measurable_kernel (a : ℂ) : Measurable (kernel a) := by
  exact Complex.measurable_ofReal.comp (Real.measurable_log.comp
    (((fourier 1).continuous.sub continuous_const).norm.measurable))

theorem integrable_kernel_volume (a : ℂ) : Integrable (kernel a) volume := by
  have hi := (Complex.ofRealCLM.integrable_comp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp (intervalIntegrable_angular a)))
  apply ((AddCircle.measurePreserving_mk (2 * Real.pi) 0).integrable_comp
    (measurable_kernel a).aestronglyMeasurable).mp
  have hii : Integrable (fun θ : ℝ => kernel a (θ : AddCircle (2 * Real.pi)))
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    hi.congr (Eventually.of_forall fun θ => (kernel_coe a θ).symm)
  simpa only [Function.comp_def, zero_add] using hii

theorem integrable_kernel (a : ℂ) : Integrable (kernel a) AddCircle.haarAddCircle := by
  have hi := integrable_kernel_volume a
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hi
  exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp hi

theorem normalized_angular_zero {a : ℂ} (ha : ‖a‖ ≤ 1) :
    (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, angular a θ) = 0 := by
  have hmean : Real.circleAverage (fun z : ℂ => Real.log ‖z - a‖) 0 1 = 0 := by
    rcases ha.lt_or_eq with hlt | heq
    · exact circleAverage_log_norm_sub_const₀ hlt
    · exact circleAverage_log_norm_sub_const₁ heq
  have he : (fun θ : ℝ => Real.log ‖circleMap 0 1 θ - a‖) = angular a := by
    funext θ
    simp [angular, circleMap, mul_comm]
  simpa only [Real.circleAverage, he, smul_eq_mul] using hmean

theorem integral_angular_zero {a : ℂ} (ha : ‖a‖ ≤ 1) :
    (∫ θ in 0..2 * Real.pi, angular a θ) = 0 := by
  exact (mul_eq_zero.mp (normalized_angular_zero ha)).resolve_left
    (inv_ne_zero Real.two_pi_pos.ne')

theorem coefficient_eq_angular (a : ℂ) (m : ℤ) :
    fourierCoeff (kernel a) m = (1 / (2 * Real.pi) : ℝ) •
      ∫ θ in 0..2 * Real.pi, Complex.exp (-Complex.I * m * θ) * (angular a θ : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (kernel a) m 0]
  simp only [zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change fourier (-m) (θ : AddCircle (2 * Real.pi)) • kernel a (θ : AddCircle (2 * Real.pi)) =
    Complex.exp (-Complex.I * m * θ) * (angular a θ : ℂ)
  rw [fourier_coe_source, kernel_coe]
  simp only [smul_eq_mul, Int.cast_neg]
  congr 2
  ring

theorem fourierCoeff_zero {a : ℂ} (ha : ‖a‖ ≤ 1) : fourierCoeff (kernel a) 0 = 0 := by
  rw [coefficient_eq_angular]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_ofReal, integral_angular_zero ha, Complex.ofReal_zero, smul_zero]


/-- The literal real logarithmic circle kernel in the manuscript. -/
def L0 (θ : ℝ) : ℝ := angular 1 θ

theorem kernel_one_coe (θ : ℝ) :
    kernel 1 (θ : AddCircle (2 * Real.pi)) = (L0 θ : ℂ) := kernel_coe 1 θ

theorem intervalIntegrable_L0 : IntervalIntegrable L0 volume 0 (2 * Real.pi) :=
  intervalIntegrable_angular 1

theorem fourierCoeff_L0_zero : fourierCoeff (kernel 1) 0 = 0 :=
  fourierCoeff_zero (by simp)

end EulerLean.Patch.CircularLogFourier
