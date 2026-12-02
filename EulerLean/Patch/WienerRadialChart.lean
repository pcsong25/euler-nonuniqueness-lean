import EulerLean.Patch.WienerLowChartStability
import EulerLean.Patch.FourierRadialConstraints
import EulerLean.Patch.SingularContour

/-!
# The constructed low-mode chart gives actual centered unit-area patches

Source: PDF page82. The actual selected Banach fixed point supplies the
three low coefficients. Its proved real symmetry, actual weighted
summability and coefficient constraints give a positive periodic C1
radial profile. The literal radial-domain density has unit mass and zero
first moment, with both genuine integrability certificates.

Its singular canonical self-velocity obeys the actual boundary formula
(7.11). No area/centroid/contour formula is assumed as a chart field, and
no contour evolution or patch-existence theorem is claimed here.
-/

noncomputable section
namespace EulerLean.Patch.WienerRadialChart

open Set MeasureTheory WeightedWienerSpace WienerProjections WienerLowChart
open WienerLowChartStability WienerReality CircularMultiplier FourierRadialConstraints

variable {ρ : ℝ} (hρ : 0 ≤ ρ)

def shapeCoefficients (v : Space ℤ) : ℤ → ℂ :=
  coefficients (weight ρ 1) (v + chart hρ 1 v)

def radius (v : Space ℤ) : ℝ → ℝ := profile (shapeCoefficients hρ v)

theorem coefficient_summability (v : Space ℤ) :
    Summable (fun m => ‖shapeCoefficients hρ v m‖) :=
  WeightedWienerLaws.summable_norm_coefficients (weight ρ 1) (one_le_weight hρ 1) _

theorem coefficient_sum_le (v : Space ℤ) :
    (∑' m, ‖shapeCoefficients hρ v m‖) ≤ ‖v + chart hρ 1 v‖ := by
  rw [norm_eq_weighted_sum (weight_pos ρ 1)]
  apply Summable.tsum_le_tsum _ (coefficient_summability hρ v)
    (summable_coefficients (weight_pos ρ 1) _)
  intro m
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ 1 m)

theorem derivative_summability (v : Space ℤ) :
    Summable (fun m : ℤ => |(m : ℝ)| * ‖shapeCoefficients hρ v m‖) := by
  have hs := summable_coefficients (weight_pos ρ 1) (v + chart hρ 1 v)
  apply hs.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  intro m
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he : 1 ≤ Real.exp (ρ * |(m : ℝ)|) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hρ (abs_nonneg _))
  change |(m : ℝ)| ≤ (1 + |(m : ℝ)|) ^ 1 * Real.exp (ρ * |(m : ℝ)|)
  rw [pow_one]
  exact (by linarith only : |(m : ℝ)| ≤ 1 + |(m : ℝ)|).trans
    (le_mul_of_one_le_right (by positivity) he)

theorem coefficients_real (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (hreal : reality v = v)
    (m : ℤ) : shapeCoefficients hρ v (-m) = star (shapeCoefficients hρ v m) := by
  apply coefficients_conjugate_symmetric (weight ρ 1) (even_weight ρ 1)
  rw [reality_add, hreal, chart_real hρ 1 v hv hreal]

theorem coefficient_sum_small (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) :
    (∑' m, ‖shapeCoefficients hρ v m‖) < 1 := by
  have hc := (chart_spec hρ 1 v hv).1
  have hn := (norm_add_le_small v (chart hρ 1 v) hv hc).2
  exact (coefficient_sum_le hρ v).trans_lt (hn.trans_lt (by norm_num))

theorem contDiff_one_radius (v : Space ℤ) : ContDiff ℝ 1 (radius hρ v) :=
  contDiff_one_profile (coefficient_summability hρ v) (derivative_summability hρ v)

theorem periodic_radius (v : Space ℤ) : Function.Periodic (radius hρ v) (2 * Real.pi) :=
  periodic_profile (shapeCoefficients hρ v)

theorem radius_positive (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) : ∀ θ, 0 < radius hρ v θ :=
  profile_positive (coefficient_summability hρ v) (coefficient_sum_small hρ v hv)

theorem unit_mass (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16)
    (hhigh : low v = 0) (hreal : reality v = v) :
    Integrable (RadialAreaCentroid.density (radius hρ v)) volume ∧
      (∫ y : Plane, RadialAreaCentroid.density (radius hρ v) y) = 1 := by
  have hc := chart_source_constraints hρ 1 v hv hhigh
  exact unit_mass_of_coefficients (coefficient_summability hρ v)
    (coefficients_real hρ v hv hreal) (coefficient_sum_small hρ v hv) hc.2.1

theorem centered (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16)
    (hhigh : low v = 0) (hreal : reality v = v) :
    Integrable (fun y : Plane => RadialAreaCentroid.density (radius hρ v) y • y) volume ∧
      (∫ y : Plane, RadialAreaCentroid.density (radius hρ v) y • y) = 0 := by
  have hc := chart_source_constraints hρ 1 v hv hhigh
  exact centered_of_coefficients (coefficient_summability hρ v)
    (coefficients_real hρ v hv hreal) (coefficient_sum_small hρ v hv) (hc.2.2 (-1) (Or.inl rfl))

theorem canonicalVelocity_boundary (σ : ℝ) (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (θ : ℝ) :
    Integrable (fun y => (RadialDomain.domain (radius hρ v)).indicator (fun _ => σ / Real.pi) y •
      EulerLean.kernel (RadialDomain.contour (radius hρ v) θ - y)) volume ∧
    IntervalIntegrable (fun β => Real.log ‖RadialDomain.contour (radius hρ v) θ -
      RadialDomain.contour (radius hρ v) β‖ • deriv (RadialDomain.contour (radius hρ v)) β)
      volume 0 (2 * Real.pi) ∧
    Euler.canonicalVelocity ((RadialDomain.domain (radius hρ v)).indicator (fun _ => σ / Real.pi))
      (RadialDomain.contour (radius hρ v) θ) =
      -(σ / Real.pi) • ∫ β in 0..2 * Real.pi,
        Real.log ‖RadialDomain.contour (radius hρ v) θ - RadialDomain.contour (radius hρ v) β‖ •
          deriv (RadialDomain.contour (radius hρ v)) β :=
  SingularContour.canonicalVelocity_patch_eq_boundary_source σ (contDiff_one_radius hρ v)
    (radius_positive hρ v hv) (periodic_radius hρ v) θ

end EulerLean.Patch.WienerRadialChart
