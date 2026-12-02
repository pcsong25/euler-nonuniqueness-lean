import EulerLean.Patch.FourierReconstruction
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Genuine angular derivatives of reconstructed Fourier series

Actual absolute summability of the coefficients and of their frequency
weighted norms supplies the hypotheses of the primary differentiation
theorem for infinite series. The reconstructed periodic function is C1
and its derivative has the ACTUAL coefficients I*m*f_m. No smoothness,
derivative formula or contour equation is supplied as an assumption.
-/

noncomputable section
namespace EulerLean.Patch.FourierAngularDerivative

open Set Filter MeasureTheory Complex FourierReconstruction
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def angular (f : ℤ → ℂ) (θ : ℝ) : ℂ := reconstruct f (θ : 𝕋)
def derivativeCoefficients (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  Complex.I * ((m : ℝ) : ℂ) * f m

theorem continuous_angular (f : ℤ → ℂ) : Continuous (angular f) :=
  (reconstruct f).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))

theorem periodic_angular (f : ℤ → ℂ) : Function.Periodic (angular f) (2 * Real.pi) := by
  intro θ
  simp only [angular, AddCircle.coe_add_period]

theorem angular_eq_tsum {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : ℝ) :
    angular f θ = ∑' m : ℤ, f m * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ)) := by
  rw [angular, apply_eq_tsum hf]
  apply tsum_congr
  intro m
  rw [CircularLogFourier.fourier_coe_source]
  simp only [Complex.ofReal_intCast]

theorem norm_derivativeCoefficients (f : ℤ → ℂ) (m : ℤ) :
    ‖derivativeCoefficients f m‖ = |(m : ℝ)| * ‖f m‖ := by
  simp only [derivativeCoefficients, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

theorem summable_derivativeCoefficients {f : ℤ → ℂ}
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) :
    Summable (fun m => ‖derivativeCoefficients f m‖) := by
  simpa only [norm_derivativeCoefficients] using hdf

theorem norm_character_exp (m : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem hasDerivAt_character_exp (m : ℤ) (θ : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (y : ℂ)))
      ((Complex.I * ((m : ℝ) : ℂ)) * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ))) θ := by
  have he : HasDerivAt
      (fun y : ℝ => Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (y : ℂ)))
      (Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ)) * (Complex.I * ((m : ℝ) : ℂ))) θ := by
    simpa only [Complex.ofReal_one, mul_one] using!
      (((hasDerivAt_id θ).ofReal_comp).const_mul (Complex.I * ((m : ℝ) : ℂ))).cexp
  exact he.congr_deriv (mul_comm _ _)

theorem hasDerivAt_angular {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (θ : ℝ) :
    HasDerivAt (angular f) (angular (derivativeCoefficients f) θ) θ := by
  have hTerm (m : ℤ) (y : ℝ) :
      HasDerivAt (fun z : ℝ => f m * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (z : ℂ)))
        (derivativeCoefficients f m * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (y : ℂ))) y := by
    convert! (hasDerivAt_character_exp m y).const_mul (f m) using 1
    dsimp only [derivativeCoefficients]
    ring
  have hBound (m : ℤ) (y : ℝ) :
      ‖derivativeCoefficients f m * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (y : ℂ))‖ ≤
        |(m : ℝ)| * ‖f m‖ := by
    rw [norm_mul, norm_character_exp, mul_one, norm_derivativeCoefficients]
  have hAtZero : Summable (fun m : ℤ =>
      f m * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) := by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hf.of_norm
  have hh := hasDerivAt_tsum hdf hTerm hBound hAtZero θ
  simpa only [← angular_eq_tsum hf, ← angular_eq_tsum (summable_derivativeCoefficients hdf)] using hh

theorem contDiff_one_angular {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) : ContDiff ℝ 1 (angular f) := by
  apply contDiff_one_iff_deriv.mpr
  constructor
  · exact fun θ => (hasDerivAt_angular hf hdf θ).differentiableAt
  · have he : deriv (angular f) = angular (derivativeCoefficients f) :=
      funext fun θ => (hasDerivAt_angular hf hdf θ).deriv
    rw [he]
    exact continuous_angular _

theorem contDiff_one_real_angular {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) :
    ContDiff ℝ 1 (fun θ => (angular f θ).re) :=
  Complex.reCLM.contDiff.comp (contDiff_one_angular hf hdf)

end EulerLean.Patch.FourierAngularDerivative
