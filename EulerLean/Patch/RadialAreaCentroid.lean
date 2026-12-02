import EulerLean.Patch.RadialDomain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Actual area and first moments of a positive radial patch

Source: the area and centroid constraints on PDF page82. The density is
the literal indicator of the actual radial domain divided by pi. True
bounded-domain integrability precedes the proved polar substitution.
Radial integration gives the factors1/2 and1/3, hence the exact mass and
first moment formulas. Unit mass and zero centroid follow only from
the displayed actual profile constraints; they are not built into the
density definition. Periodic profiles convert the angular interval
[-pi,pi] to the source's [0,2*pi] by ordinary periodic integration.
No contour evolution or low-mode existence theorem is assumed.
-/

noncomputable section
namespace EulerLean.Patch.RadialAreaCentroid

open Set MeasureTheory Metric Euler
open scoped Interval

def density (R : ℝ → ℝ) : Plane → ℝ :=
  (RadialDomain.domain R).indicator (fun _ => Real.pi⁻¹)

theorem integrable_density {R : ℝ → ℝ} (hR : Continuous R) :
    Integrable (density R) volume :=
  (RadialDomain.integrableOn_domain hR (continuous_const : Continuous (fun _ : Plane => Real.pi⁻¹))).integrable_indicator
    (RadialDomain.measurableSet_domain hR)

theorem area_integral {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    (∫ _y : Plane in RadialDomain.domain R, (1 : ℝ)) =
      (1 / 2 : ℝ) * ∫ θ in -Real.pi..Real.pi, (R θ) ^ 2 := by
  rw [RadialDomain.integral_domain_polar hR hpos continuous_const]
  simp only [smul_eq_mul, mul_one, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  rw [intervalIntegral.integral_div]
  ring

theorem first_moment_integral {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    (∫ y : Plane in RadialDomain.domain R, y) =
      (1 / 3 : ℝ) • ∫ θ in -Real.pi..Real.pi, (R θ) ^ 3 • kernelCircle 1 θ := by
  rw [RadialDomain.integral_domain_polar (G := fun y : Plane => y) hR hpos continuous_id]
  have hk (r θ : ℝ) : kernelCircle r θ = r • kernelCircle 1 θ := by
    simpa only [one_mul, one_smul] using RadialDomain.kernelCircle_mul 1 r θ
  have hi (θ : ℝ) : (∫ r in (0 : ℝ)..R θ, r • kernelCircle r θ) =
      (1 / 3 : ℝ) • ((R θ) ^ 3 • kernelCircle 1 θ) := by
    have he : (fun r : ℝ => r • kernelCircle r θ) =
        fun r : ℝ => r ^ 2 • kernelCircle 1 θ := by
      funext r
      rw [hk r θ, smul_smul, pow_two]
    rw [he, intervalIntegral.integral_smul_const, integral_pow, smul_smul]
    congr 1
    ring
  simp_rw [hi]
  exact intervalIntegral.integral_smul _ _

theorem mass {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    (∫ y : Plane, density R y) =
      (1 / (2 * Real.pi)) * ∫ θ in -Real.pi..Real.pi, (R θ) ^ 2 := by
  rw [density, integral_indicator (RadialDomain.measurableSet_domain hR)]
  have hc : (∫ y : Plane in RadialDomain.domain R, Real.pi⁻¹) =
      Real.pi⁻¹ * (∫ y : Plane in RadialDomain.domain R, (1 : ℝ)) := by
    simpa only [mul_one] using integral_const_mul
      (μ := (volume : Measure Plane).restrict (RadialDomain.domain R)) Real.pi⁻¹ (fun _ : Plane => (1 : ℝ))
  rw [hc, area_integral hR hpos]
  ring

theorem integrable_first_moment {R : ℝ → ℝ} (hR : Continuous R) :
    Integrable (fun y : Plane => density R y • y) volume := by
  have he : (fun y : Plane => density R y • y) =
      (RadialDomain.domain R).indicator (fun y : Plane => Real.pi⁻¹ • y) := by
    funext y
    by_cases hy : y ∈ RadialDomain.domain R <;> simp only [density, indicator, hy, ↓reduceIte, zero_smul]
  rw [he]
  exact (RadialDomain.integrableOn_domain hR
    (show Continuous (fun y : Plane => (Real.pi⁻¹ : ℝ) • y) from
      (continuous_id : Continuous (id : Plane → Plane)).const_smul (Real.pi⁻¹ : ℝ))).integrable_indicator
    (RadialDomain.measurableSet_domain hR)

theorem first_moment {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    (∫ y : Plane, density R y • y) =
      (1 / (3 * Real.pi) : ℝ) • ∫ θ in -Real.pi..Real.pi, (R θ) ^ 3 • kernelCircle 1 θ := by
  have he : (fun y : Plane => density R y • y) =
      (RadialDomain.domain R).indicator (fun y : Plane => Real.pi⁻¹ • y) := by
    funext y
    by_cases hy : y ∈ RadialDomain.domain R <;> simp only [density, indicator, hy, ↓reduceIte, zero_smul]
  rw [he, integral_indicator (RadialDomain.measurableSet_domain hR), integral_smul,
    first_moment_integral hR hpos, smul_smul]
  congr 1
  ring

theorem unit_mass {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ)
    (hArea : (∫ θ in -Real.pi..Real.pi, (R θ) ^ 2) = 2 * Real.pi) :
    (∫ y : Plane, density R y) = 1 := by
  rw [mass hR hpos, hArea]
  field_simp [Real.pi_ne_zero]

theorem centered {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ)
    (hMoment : (∫ θ in -Real.pi..Real.pi, (R θ) ^ 3 • kernelCircle 1 θ) = 0) :
    (∫ y : Plane, density R y • y) = 0 := by
  rw [first_moment hR hpos, hMoment, smul_zero]

end EulerLean.Patch.RadialAreaCentroid
