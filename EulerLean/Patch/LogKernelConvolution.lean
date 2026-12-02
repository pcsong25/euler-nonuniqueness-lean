import EulerLean.Patch.CircularLogCoefficients
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual circular log convolution and its first linear velocity contribution

Source: PDF page83, the logarithmic-kernel term immediately below (7.15).
This uses the actual L0(theta)=log|exp(I*theta)-1|, with the coefficient
values proved from its genuine logarithm series and L1 Abel limit.

The shifted kernel and every character-tested row are integrable BEFORE
Haar translation. Transfer to the real angular interval supplies the exact
factor 2*pi. The resulting logarithmic contribution on the radial mode
exp(I*m*theta) is I*epsilon*sign(m+1)*exp(I*(m+1)*theta), including the
vanishing m=-1 term. The differentiated boundary mode is an actual
real-differentiable exponential, not a supplied derivative.

This is a monomial calculation for ONE part of the source linearization.
The regular-log divided differences, an actual Frechet derivative of the
contour map, nonlinear estimates and contour evolution remain separate.
-/

noncomputable section
namespace EulerLean.Patch.LogKernelConvolution
open Set Filter MeasureTheory Complex CircularLogFourier
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)

theorem fourier_add_argument (m : ℤ) (x y : 𝕋) :
    fourier m (x + y) = fourier m x * fourier m y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_sub_argument (m : ℤ) (x y : 𝕋) :
    fourier m (x - y) = fourier m x * fourier (-m) y := by
  rw [sub_eq_add_neg, fourier_add_argument]
  simp only [fourier_apply, zsmul_neg, neg_smul]

theorem integrable_shifted_kernel (x : 𝕋) :
    Integrable (fun y => CircularLogFourier.kernel 1 (x - y)) Haar :=
  (CircularLogFourier.integrable_kernel 1).comp_sub_left x

theorem integrable_shifted_test (m : ℤ) (x : 𝕋) :
    Integrable (fun y => CircularLogFourier.kernel 1 (x - y) * fourier m y) Haar := by
  simpa only [smul_eq_mul, mul_comm] using (integrable_shifted_kernel x).fourier_smul m

theorem integral_shifted_test (m : ℤ) (x : 𝕋) :
    (∫ y : 𝕋, CircularLogFourier.kernel 1 (x - y) * fourier m y ∂Haar) =
      fourier m x * fourierCoeff (CircularLogFourier.kernel 1) m := by
  have hi := integrable_shifted_test m x
  rw [← integral_sub_left_eq_self (fun y : 𝕋 =>
    CircularLogFourier.kernel 1 (x - y) * fourier m y) Haar x]
  simp only [sub_sub_cancel, fourier_sub_argument]
  rw [fourierCoeff, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [smul_eq_mul]
  ring


theorem angular_test_eq (m : ℤ) (θ β : ℝ) :
    CircularLogFourier.kernel 1 ((θ : 𝕋) - (β : 𝕋)) * fourier m (β : 𝕋) =
      (CircularLogFourier.L0 (θ - β) : ℂ) * Complex.exp (Complex.I * m * β) := by
  rw [← AddCircle.coe_sub, CircularLogFourier.kernel_one_coe,
    CircularLogFourier.fourier_coe_source]

theorem angular_shifted_test (m : ℤ) (θ : ℝ) :
    IntervalIntegrable (fun β : ℝ => (CircularLogFourier.L0 (θ - β) : ℂ) *
      Complex.exp (Complex.I * m * β)) volume 0 (2 * Real.pi) ∧
    (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
      Complex.exp (Complex.I * m * β)) =
      (2 * Real.pi : ℝ) • (Complex.exp (Complex.I * m * θ) *
        fourierCoeff (CircularLogFourier.kernel 1) m) := by
  let F : 𝕋 → ℂ := fun y => CircularLogFourier.kernel 1 ((θ : 𝕋) - y) * fourier m y
  have hiH : Integrable F Haar := integrable_shifted_test m (θ : 𝕋)
  have hiV : Integrable F (volume : Measure 𝕋) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mpr hiH
  have hiR := ((AddCircle.measurePreserving_mk (2 * Real.pi) 0).integrable_comp
    hiV.aestronglyMeasurable).mpr hiV
  have hiR' : Integrable (fun β : ℝ => F (β : 𝕋))
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
    simpa only [Function.comp_def, zero_add] using hiR
  refine ⟨?_, ?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
    exact hiR'.congr (Eventually.of_forall (angular_test_eq m θ))
  · have hh := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 F
    rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le] at hh
    have hleft : (∫ β in (0 : ℝ)..2 * Real.pi, F (β : 𝕋)) =
        ∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
          Complex.exp (Complex.I * m * β) := by
      apply intervalIntegral.integral_congr
      intro β _
      exact angular_test_eq m θ β
    rw [hleft] at hh
    rw [hh]
    congr 1
    exact (integral_shifted_test m (θ : 𝕋)).trans
      (by rw [CircularLogFourier.fourier_coe_source])


theorem angular_convolution_nonzero (m : ℤ) (hm : m ≠ 0) (θ : ℝ) :
    (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
      Complex.exp (Complex.I * m * β)) =
      -(Real.pi / |(m : ℝ)| : ℝ) • Complex.exp (Complex.I * m * θ) := by
  rw [(angular_shifted_test m θ).2, CircularLogCoefficients.boundary_coefficient_nonzero m hm]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hmA : ((|(m : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mpr hmR)
  field_simp [hπ, hmA]

theorem angular_convolution_zero (θ : ℝ) :
    (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
      Complex.exp (Complex.I * (0 : ℤ) * β)) = 0 := by
  rw [(angular_shifted_test 0 θ).2, CircularLogFourier.fourierCoeff_L0_zero, mul_zero, smul_zero]

theorem div_abs_eq_sign (n : ℤ) : (n : ℝ) / |(n : ℝ)| = (n.sign : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply (div_eq_iff (abs_ne_zero.mpr hnR)).mpr
  have hh := Int.sign_mul_abs n
  exact_mod_cast hh.symm

def boundaryMode (n : ℤ) (β : ℝ) : ℂ := Complex.exp (Complex.I * n * β)
def boundaryModeDerivative (n : ℤ) (β : ℝ) : ℂ :=
  Complex.I * n * Complex.exp (Complex.I * n * β)

theorem hasDerivAt_boundaryMode (n : ℤ) (β : ℝ) :
    HasDerivAt (boundaryMode n) (boundaryModeDerivative n β) β := by
  have hd : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * n * s))
      (Complex.exp (Complex.I * n * β) * (Complex.I * n)) β := by
    simpa only [Complex.ofReal_one, mul_one] using!
      (((hasDerivAt_id β).ofReal_comp).const_mul (Complex.I * n)).cexp
  change HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * n * s))
    (Complex.I * n * Complex.exp (Complex.I * n * β)) β
  simpa only [mul_comm] using hd

theorem integrable_velocity_test (n : ℤ) (θ : ℝ) :
    IntervalIntegrable (fun β : ℝ => (CircularLogFourier.L0 (θ - β) : ℂ) *
      boundaryModeDerivative n β) volume 0 (2 * Real.pi) := by
  have hi := (angular_shifted_test n θ).1.const_mul (Complex.I * n)
  apply hi.congr
  intro β _
  dsimp only [boundaryModeDerivative]
  ring

theorem integral_velocity_test (n : ℤ) (θ : ℝ) :
    (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
      boundaryModeDerivative n β) =
      (Complex.I * n) * (∫ β in (0 : ℝ)..2 * Real.pi,
        (CircularLogFourier.L0 (θ - β) : ℂ) * Complex.exp (Complex.I * n * β)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro β _
  dsimp only [boundaryModeDerivative]
  ring

theorem first_linear_velocity_frequency (ε : ℝ) (n : ℤ) (θ : ℝ) :
    (-ε / Real.pi : ℝ) •
      (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
        boundaryModeDerivative n β) =
      Complex.I * (ε : ℂ) * (n.sign : ℂ) * Complex.exp (Complex.I * n * θ) := by
  rw [integral_velocity_test]
  by_cases hn : n = 0
  · simp [hn]
  rw [angular_convolution_nonzero n hn]
  have hs := congrArg Complex.ofReal (div_abs_eq_sign n)
  simp only [Complex.ofReal_div, Complex.ofReal_intCast] at hs
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc
    _ = Complex.I * (ε : ℂ) * ((n : ℂ) / ((|(n : ℝ)| : ℝ) : ℂ)) *
        Complex.exp (Complex.I * n * θ) := by field_simp [hπ]
    _ = _ := by rw [hs]


theorem boundaryMode_shift (m : ℤ) (β : ℝ) :
    boundaryMode (m + 1) β = Complex.exp (Complex.I * β) * Complex.exp (Complex.I * m * β) := by
  unfold boundaryMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The logarithmic contribution on the radial perturbation exp(I*m*beta). -/
theorem first_linear_velocity_mode (ε : ℝ) (m : ℤ) (θ : ℝ) :
    IntervalIntegrable (fun β : ℝ => (CircularLogFourier.L0 (θ - β) : ℂ) *
      boundaryModeDerivative (m + 1) β) volume 0 (2 * Real.pi) ∧
    (-ε / Real.pi : ℝ) •
      (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
        boundaryModeDerivative (m + 1) β) =
      Complex.I * (ε : ℂ) * ((m + 1).sign : ℂ) *
        Complex.exp (Complex.I * ((m : ℂ) + 1) * θ) := by
  refine ⟨integrable_velocity_test (m + 1) θ, ?_⟩
  simpa only [Int.cast_add, Int.cast_one] using first_linear_velocity_frequency ε (m + 1) θ

theorem first_linear_velocity_minus_one (ε : ℝ) (θ : ℝ) :
    (-ε / Real.pi : ℝ) •
      (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) *
        boundaryModeDerivative ((-1 : ℤ) + 1) β) = 0 := by
  simpa only [neg_add_cancel, Int.sign_zero, Int.cast_zero, mul_zero, zero_mul]
    using first_linear_velocity_frequency ε 0 θ

end EulerLean.Patch.LogKernelConvolution
