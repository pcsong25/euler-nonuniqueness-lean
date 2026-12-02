import EulerLean.Patch.FourierReconstructionProduct
import EulerLean.Patch.FourierAngularDerivative
import EulerLean.Patch.RadialAreaCentroid

/-!
# Actual radial profiles and their physical constraints

Source: PDF page82, (7.14). The coefficient sequence reconstructs an
actual periodic function. Conjugate symmetry proves that it is real;
small absolute coefficient sum proves positivity of its radial profile.
Actual Fourier coefficient recovery and multiplication connect the
literal low-mode equations to physical area and first moments.

No symmetry, normalization or centroid condition is built into the
radial-domain density. No contour equation or evolution is assumed.
-/

noncomputable section
namespace EulerLean.Patch.FourierRadialConstraints

open Set Filter MeasureTheory Complex FourierReconstruction FourierAngularDerivative
open FourierReconstructionProduct WienerConvolution
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)

def profile (f : ℤ → ℂ) (θ : ℝ) : ℝ := 1 + (angular f θ).re

theorem real_reconstruct {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m : ℤ, f (-m) = star (f m)) (x : 𝕋) :
    ((reconstruct f x).re : ℂ) = reconstruct f x := by
  apply Complex.conj_eq_iff_re.mp
  rw [apply_eq_tsum hf]
  change Complex.conjCLE.toContinuousLinearMap (∑' m : ℤ, f m * fourier m x) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum (hasSum_apply hf x).summable]
  change (∑' m : ℤ, star (f m * fourier m x)) = _
  rw [← (Equiv.neg ℤ).tsum_eq (fun m : ℤ => star (f m * fourier m x))]
  apply tsum_congr
  intro m
  simp only [Equiv.neg_apply, hreal, fourier_neg, star_mul, star_star]
  change star (star (fourier m x)) * f m = f m * fourier m x
  rw [star_star, mul_comm]

theorem continuous_profile (f : ℤ → ℂ) : Continuous (profile f) :=
  continuous_const.add (Complex.continuous_re.comp (continuous_angular f))

theorem periodic_profile (f : ℤ → ℂ) : Function.Periodic (profile f) (2 * Real.pi) := by
  intro θ
  simp only [profile, periodic_angular f θ]

theorem contDiff_one_profile {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) :
    ContDiff ℝ 1 (profile f) :=
  contDiff_const.add (contDiff_one_real_angular hf hdf)

theorem profile_positive {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hsmall : (∑' m : ℤ, ‖f m‖) < 1) (θ : ℝ) : 0 < profile f θ := by
  have hnorm : ‖angular f θ‖ ≤ ∑' m : ℤ, ‖f m‖ := norm_apply_le hf (θ : 𝕋)
  have hreal := Complex.abs_re_le_norm (angular f θ)
  have hlo := neg_abs_le (angular f θ).re
  dsimp only [profile]
  linarith

theorem profile_complex {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m : ℤ, f (-m) = star (f m)) (θ : ℝ) :
    (profile f θ : ℂ) = 1 + reconstruct f (θ : 𝕋) := by
  simp only [profile, Complex.ofReal_add, Complex.ofReal_one, angular, real_reconstruct hf hreal]

theorem integrable_continuous (G : C(𝕋, ℂ)) : Integrable G Haar :=
  G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_character (G : C(𝕋, ℂ)) (m : ℤ) :
    (∫ θ in -Real.pi..Real.pi, fourier (-m) (θ : 𝕋) * G (θ : 𝕋)) =
      (2 * Real.pi : ℝ) • fourierCoeff G m := by
  have hh := fourierCoeff_eq_intervalIntegral G m (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hh
  rw [hh, smul_smul]
  simp only [mul_one_div_cancel Real.two_pi_pos.ne', one_smul, smul_eq_mul]

theorem fourierCoeff_one (m : ℤ) :
    fourierCoeff (fun _ : 𝕋 => (1 : ℂ)) m = if m = 0 then 1 else 0 := by
  rw [show (fun _ : 𝕋 => (1 : ℂ)) = (fourier 0 : 𝕋 → ℂ) from funext (fun _ => fourier_zero.symm)]
  have hh := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) 0) m
  simpa only [Pi.single_apply, eq_comm] using hh

theorem coefficient_square {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (m : ℤ) :
    fourierCoeff (fun x : 𝕋 => (1 + reconstruct f x) ^ 2) m =
      (if m = 0 then 1 else 0) + 2 * f m + convolution f f m := by
  have hs := (summable_norm_convolution hf hf).1
  have he : (fun x : 𝕋 => (1 + reconstruct f x) ^ 2) =
      (fun _ : 𝕋 => (1 : ℂ)) + (fun x : 𝕋 => 2 * reconstruct f x) +
        (reconstruct (convolution f f) : 𝕋 → ℂ) := by
    funext x
    rw [reconstruct_convolution hf hf]
    simp only [Pi.add_apply, ContinuousMap.mul_apply]
    ring
  rw [he, fourierCoeff.add ((integrable_const _).add ((integrable_reconstruct hf).const_mul 2))
    (integrable_reconstruct hs), fourierCoeff.add (integrable_const _) ((integrable_reconstruct hf).const_mul 2)]
  simp only [Pi.add_apply, fourierCoeff_one, fourierCoeff.const_mul, fourierCoeff_reconstruct hf,
    fourierCoeff_reconstruct hs]

theorem coefficient_cube {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (m : ℤ) :
    fourierCoeff (fun x : 𝕋 => (1 + reconstruct f x) ^ 3) m =
      (if m = 0 then 1 else 0) + 3 * f m + 3 * convolution f f m +
        convolution f (convolution f f) m := by
  have hs := (summable_norm_convolution hf hf).1
  have hss := (summable_norm_convolution hf hs).1
  have he : (fun x : 𝕋 => (1 + reconstruct f x) ^ 3) =
      ((fun _ : 𝕋 => (1 : ℂ)) + (fun x : 𝕋 => 3 * reconstruct f x) +
        (fun x : 𝕋 => 3 * reconstruct (convolution f f) x)) +
          (reconstruct (convolution f (convolution f f)) : 𝕋 → ℂ) := by
    funext x
    rw [reconstruct_convolution hf hs, reconstruct_convolution hf hf]
    simp only [Pi.add_apply, ContinuousMap.mul_apply]
    ring
  have hi := (integrable_const (1 : ℂ) : Integrable (fun _ : 𝕋 => (1 : ℂ)) Haar)
  have h1 := (integrable_reconstruct hf).const_mul (3 : ℂ)
  have h2 := (integrable_reconstruct hs).const_mul (3 : ℂ)
  rw [he, fourierCoeff.add ((hi.add h1).add h2) (integrable_reconstruct hss),
    fourierCoeff.add (hi.add h1) h2, fourierCoeff.add hi h1]
  simp only [Pi.add_apply, fourierCoeff_one, fourierCoeff.const_mul, fourierCoeff_reconstruct hf,
    fourierCoeff_reconstruct hs, fourierCoeff_reconstruct hss]

theorem area_constraint {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m : ℤ, f (-m) = star (f m))
    (hzero : f 0 = (-1 / 2 : ℂ) * convolution f f 0) :
    (∫ θ in -Real.pi..Real.pi, (profile f θ) ^ 2) = 2 * Real.pi := by
  let G : C(𝕋, ℂ) := ⟨fun x => (1 + reconstruct f x) ^ 2,
    (continuous_const.add (reconstruct f).continuous).pow 2⟩
  have hG : fourierCoeff G 0 = 1 := by
    change fourierCoeff (fun x : 𝕋 => (1 + reconstruct f x) ^ 2) 0 = 1
    rw [coefficient_square hf]
    norm_num
    linear_combination 2 * hzero
  have hi := integral_character G 0
  simp only [neg_zero, fourier_zero, one_mul, hG, Complex.real_smul, mul_one] at hi
  apply Complex.ofReal_injective
  calc
    ((∫ θ in -Real.pi..Real.pi, (profile f θ) ^ 2 : ℝ) : ℂ) =
        ∫ θ in -Real.pi..Real.pi, (((profile f θ) ^ 2 : ℝ) : ℂ) :=
      (intervalIntegral.integral_ofReal).symm
    _ = ∫ θ in -Real.pi..Real.pi, G (θ : 𝕋) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [Complex.ofReal_pow, profile_complex hf hreal, G, ContinuousMap.coe_mk]
    _ = ((2 * Real.pi : ℝ) : ℂ) := hi

theorem kernelCircle_one_fourier (θ : ℝ) :
    Euler.kernelCircle 1 θ = fourier 1 (θ : 𝕋) := by
  rw [CircularLogFourier.fourier_coe_source]
  simp only [Int.cast_one, mul_one]
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp [Euler.kernelCircle]

theorem centroid_constraint {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m : ℤ, f (-m) = star (f m))
    (hfirst : f (-1) = -convolution f f (-1) -
      (1 / 3 : ℂ) * convolution f (convolution f f) (-1)) :
    (∫ θ in -Real.pi..Real.pi, (profile f θ) ^ 3 • Euler.kernelCircle 1 θ) = 0 := by
  let G : C(𝕋, ℂ) := ⟨fun x => (1 + reconstruct f x) ^ 3,
    (continuous_const.add (reconstruct f).continuous).pow 3⟩
  have hG : fourierCoeff G (-1) = 0 := by
    change fourierCoeff (fun x : 𝕋 => (1 + reconstruct f x) ^ 3) (-1) = 0
    rw [coefficient_cube hf]
    norm_num
    linear_combination 3 * hfirst
  have hi := integral_character G (-1)
  norm_num only [neg_neg, hG, smul_zero] at hi
  calc
    _ = ∫ θ in -Real.pi..Real.pi, fourier 1 (θ : 𝕋) * G (θ : 𝕋) := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [kernelCircle_one_fourier, Complex.real_smul, Complex.ofReal_pow, profile_complex hf hreal]
      change (1 + reconstruct f (θ : 𝕋)) ^ 3 * fourier 1 (θ : 𝕋) =
        fourier 1 (θ : 𝕋) * (1 + reconstruct f (θ : 𝕋)) ^ 3
      exact mul_comm _ _
    _ = 0 := hi

theorem unit_mass_of_coefficients {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m : ℤ, f (-m) = star (f m))
    (hsmall : (∑' m : ℤ, ‖f m‖) < 1)
    (hzero : f 0 = (-1 / 2 : ℂ) * convolution f f 0) :
    Integrable (RadialAreaCentroid.density (profile f)) volume ∧
      (∫ y : Plane, RadialAreaCentroid.density (profile f) y) = 1 :=
  ⟨RadialAreaCentroid.integrable_density (continuous_profile f),
    RadialAreaCentroid.unit_mass (continuous_profile f) (profile_positive hf hsmall)
      (area_constraint hf hreal hzero)⟩

theorem centered_of_coefficients {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m : ℤ, f (-m) = star (f m))
    (hsmall : (∑' m : ℤ, ‖f m‖) < 1)
    (hfirst : f (-1) = -convolution f f (-1) -
      (1 / 3 : ℂ) * convolution f (convolution f f) (-1)) :
    Integrable (fun y : Plane => RadialAreaCentroid.density (profile f) y • y) volume ∧
      (∫ y : Plane, RadialAreaCentroid.density (profile f) y • y) = 0 :=
  ⟨RadialAreaCentroid.integrable_first_moment (continuous_profile f),
    RadialAreaCentroid.centered (continuous_profile f) (profile_positive hf hsmall)
      (centroid_constraint hf hreal hfirst)⟩

end EulerLean.Patch.FourierRadialConstraints
