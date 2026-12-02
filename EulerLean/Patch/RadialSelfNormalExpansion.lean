/-
Physical normal component of the original canonical radial-patch self velocity.
Source: frozen manuscript Section 7.3, equations (7.15)-(7.16).
The real normal projection here makes no complex-holomorphic extension claim.
-/
import EulerLean.Patch.RadialSelfVelocityExpansion
import EulerLean.Patch.CircularLinearReality
import EulerLean.Patch.RadialNormalProjection

noncomputable section
namespace EulerLean.Patch.RadialSelfNormalExpansion
open Euler CircularMultiplier FourierAngularDerivative FourierRadialConstraints
open LogKernelConvolution RadialSelfVelocityExpansion RadialNormalProjection
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem negative_mode (θ : ℝ) : boundaryMode (-1) θ = star (kernelCircle 1 θ) := by
  have he (m : ℤ) : boundaryMode m θ = fourier m (θ : 𝕋) := by
    simp only [boundaryMode, CircularLogFourier.fourier_coe_source]
  rw [kernelCircle_eq_mode, he, he, fourier_neg]
  rfl

theorem normal_coordinates (θ R s : ℝ) (z : Plane) :
    inner ℝ (normal R s (kernelCircle 1 θ)) z =
      (boundaryMode (-1) θ * z).re - (s / R) * (boundaryMode (-1) θ * z).im := by
  rw [normal, inner_sub_left, real_inner_smul_left, inner_coordinates, inner_coordinates,
    negative_mode]
  simp only [perp_re, perp_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem derivative_profile {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hd : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (θ : ℝ) :
    deriv (profile f) θ = (deriv (angular f) θ).re := by
  have ha := hasDerivAt_angular hf hd θ
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ ha
  rw [ha.deriv]
  exact (hx.const_add 1).deriv

theorem circular_velocity_eq_perp (ε θ : ℝ) :
    Complex.I * (ε : ℂ) * boundaryMode 1 θ = ε • perp (kernelCircle 1 θ) := by
  rw [kernelCircle_eq_mode]
  apply Complex.ext <;>
    simp only [perp_re, perp_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

def remainder (ε : ℝ) (f : ℤ → ℂ) (θ : ℝ) : ℝ :=
  (boundaryMode (-1) θ * RegularLogRemainderIntegral.velocity ε f (θ : 𝕋)).re -
    (deriv (profile f) θ / profile f θ) *
      (boundaryMode (-1) θ * (RegularLogSeriesVelocity.totalVelocity ε f θ +
        RegularLogRemainderIntegral.velocity ε f (θ : 𝕋))).im -
      ε * (deriv (profile f) θ / profile f θ - deriv (profile f) θ)

theorem actual_normal_velocity {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    inner ℝ (normal (profile f θ) (deriv (profile f) θ) (kernelCircle 1 θ))
      (canonicalVelocity ((RadialDomain.domain (profile f)).indicator (fun _ => ε / Real.pi))
        (RadialDomain.contour (profile f) θ)) =
      (angular (diagonal ε f) θ).re + remainder ε f θ := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf1
  have hlin := CircularLinearReality.actual_radial_real_part hρ hf1 hr ε θ
  unfold CircularLinearRadial.radialFirstOrder at hlin
  have hm : ((ε : ℂ) * deriv (angular f) θ).re = ε * (deriv (angular f) θ).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.sub_re, hm, ← derivative_profile hc.1 hc.2 θ] at hlin
  rw [canonical_self_velocity hρ hf hs hr ε θ, inner_add_right, inner_add_right,
    circular_velocity_eq_perp, circular_velocity ε (profile f θ) (deriv (profile f) θ)
      (by simp only [norm_kernelCircle_eq_abs, abs_one]),
    normal_coordinates, normal_coordinates]
  unfold remainder
  simp only [mul_add, Complex.add_im]
  linear_combination hlin

end EulerLean.Patch.RadialSelfNormalExpansion
