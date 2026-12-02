import EulerLean.Patch.RadialDomain

/-!
# Actual radial normal projection and the circular tangential term

Source (7.13), PDF page82. For unit e, the vector e-(s/R)Je pairs to
one with e and to zero with the actual tangent RJe+se. Thus it extracts
the radial rate independently of tangential parametrization. Its pairing
with the literal circular velocity epsilon*Je is -epsilon*s/R, fixing
the sign which contributes -epsilon*r_theta to the linearization.

The contour tangent is the genuine derivative of the actual radial
parametrization. No contour evolution is an input structure field; the
kinematic lemma states only the explicit vector identity it consumes.
-/

noncomputable section
namespace EulerLean.Patch.RadialNormalProjection

open Euler

def normal (R s : ℝ) (u : Plane) : Plane := u - (s / R) • perp u

theorem inner_coordinates (u v : Plane) :
    inner ℝ u v = u.re * v.re + u.im * v.im := by
  simp [Complex.mul_re]
  ring

theorem inner_normal_radial {u : Plane} (hu : ‖u‖ = 1) (R s : ℝ) :
    inner ℝ (normal R s u) u = 1 := by
  have hh := real_inner_self_eq_norm_sq u
  rw [inner_coordinates, hu, one_pow] at hh
  rw [inner_coordinates]
  simp only [normal, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, perp_re, perp_im]
  nlinarith only [hh]

theorem inner_normal_perp {u : Plane} (hu : ‖u‖ = 1) (R s : ℝ) :
    inner ℝ (normal R s u) (perp u) = -(s / R) := by
  have hh := real_inner_self_eq_norm_sq u
  rw [inner_coordinates, hu, one_pow] at hh
  rw [inner_coordinates]
  simp only [normal, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, perp_re, perp_im]
  nlinarith only [congrArg (fun t : ℝ => (s / R) * t) hh]

theorem inner_normal_tangent {u : Plane} (hu : ‖u‖ = 1) {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    inner ℝ (normal R s u) (R • perp u + s • u) = 0 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_normal_radial hu, inner_normal_perp hu]
  field_simp [hR]; ring

theorem circular_velocity (ε R s : ℝ) {u : Plane} (hu : ‖u‖ = 1) :
    inner ℝ (normal R s u) (ε • perp u) = -ε * s / R := by
  rw [real_inner_smul_right, inner_normal_perp hu]
  ring

theorem circular_velocity_linear_remainder (ε r s : ℝ) {u : Plane} (hu : ‖u‖ = 1)
    (hR : 1 + r ≠ 0) :
    inner ℝ (normal (1 + r) s u) (ε • perp u) =
      -ε * s + ε * (s * r / (1 + r)) := by
  rw [circular_velocity ε (1 + r) s hu]
  field_simp [hR]; ring

theorem inner_normal_contour_tangent {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (θ : ℝ) (hpos : R θ ≠ 0) :
    inner ℝ (normal (R θ) (deriv R θ) (kernelCircle 1 θ)) (deriv (RadialDomain.contour R) θ) = 0 := by
  rw [(RadialDomain.hasDerivAt_contour hR θ).deriv]
  exact inner_normal_tangent (by simp only [norm_kernelCircle_eq_abs, abs_one]) hpos _

theorem radial_rate_of_velocity {u : Plane} (hu : ‖u‖ = 1) {R : ℝ} (hR : R ≠ 0)
    (s a rate : ℝ) (V : Plane) (hvel : rate • u = V + a • (R • perp u + s • u)) :
    rate = inner ℝ (normal R s u) V := by
  have hh := congrArg (fun z : Plane => inner ℝ (normal R s u) z) hvel
  rw [real_inner_smul_right, inner_normal_radial hu, inner_add_right,
    real_inner_smul_right, inner_normal_tangent hu hR, mul_zero, add_zero, mul_one] at hh
  exact hh

end EulerLean.Patch.RadialNormalProjection
