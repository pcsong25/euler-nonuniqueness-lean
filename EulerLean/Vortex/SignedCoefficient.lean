import EulerLean.Vortex.Shape
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exact signed weighted coefficient of the leading remote strain

Source: Proposition2.4, equations(2.21),(2.25), PDF pp.18–19. This module
calculates the exponentially weighted integral of the stated leading term.
It does not yet derive that leading term or its remainder from the actual
remote point-vortex field, so it is not a proof of Proposition2.4.
-/

noncomputable section

namespace EulerLean.Vortex.SignedCoefficient

open MeasureTheory Set Filter
open scoped Topology

/-- The source's signed phase coefficient, with its exact signs and normalization. -/
def H (ψ : ℝ) : ℝ := 2 * (Real.sqrt 2 * Real.cos (2 * ψ) + Real.sin (2 * ψ))

/-- Only the leading term in(2.25), not an assumed exact remote forcing. -/
def leadingForcing (ψ s : ℝ) : ℝ :=
  24 * s * (Real.sqrt 2 * Real.cos (2 * ψ - 2 * s) - Real.sin (2 * ψ - 2 * s))

/-- A genuine antiderivative for the exponentially weighted leading forcing. -/
def weightedPrimitive (ψ s : ℝ) : ℝ :=
  Real.exp (-lambda * s) *
    ((-12 * s - 2 * Real.sqrt 2) * Real.cos (2 * ψ - 2 * s) - 2 * Real.sin (2 * ψ - 2 * s))

theorem hasDerivAt_weightedPrimitive (ψ s : ℝ) :
    HasDerivAt (weightedPrimitive ψ)
      (Real.exp (-lambda * s) * leadingForcing ψ s) s := by
  have hphase : HasDerivAt (fun t : ℝ => 2 * ψ - 2 * t) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_sub (2 * ψ)
  have hlin : HasDerivAt (fun t : ℝ => -12 * t - 2 * Real.sqrt 2) (-12) s := by
    simpa using ((hasDerivAt_id s).const_mul (-12)).sub_const (2 * Real.sqrt 2)
  have he : HasDerivAt (fun t : ℝ => Real.exp (-lambda * t))
      (Real.exp (-lambda * s) * (-lambda)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-lambda)).exp
  have hd := he.mul ((hlin.mul hphase.cos).sub (hphase.sin.const_mul 2))
  apply hd.congr_deriv
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  unfold leadingForcing lambda
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination 4 * Real.exp (-(2 * Real.sqrt 2) * s) *
    Real.cos (2 * ψ - 2 * s) * hsqrt

theorem weightedPrimitive_zero (ψ : ℝ) : weightedPrimitive ψ 0 = -H ψ := by
  simp only [weightedPrimitive, mul_zero, Real.exp_zero, zero_sub, sub_zero,
    one_mul, H]
  ring

theorem trig_factor_bound (ψ s : ℝ) :
    |Real.sqrt 2 * Real.cos (2 * ψ - 2 * s) - Real.sin (2 * ψ - 2 * s)| ≤ Real.sqrt 2 + 1 := by
  calc
    _ ≤ |Real.sqrt 2 * Real.cos (2 * ψ - 2 * s)| + |Real.sin (2 * ψ - 2 * s)| := abs_sub _ _
    _ = Real.sqrt 2 * |Real.cos (2 * ψ - 2 * s)| + |Real.sin (2 * ψ - 2 * s)| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ _ := by
      have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * ψ - 2 * s)) (Real.sqrt_nonneg 2)
      linarith [Real.abs_sin_le_one (2 * ψ - 2 * s)]

/-- Absolute convergence is proved before invoking the improper FTC. -/
theorem weighted_leadingForcing_integrable (ψ : ℝ) :
    IntegrableOn (fun s => Real.exp (-lambda * s) * leadingForcing ψ s) (Ioi 0) := by
  have ht : IntegrableOn (fun s : ℝ => s * Real.exp (-lambda * s)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (b := lambda) (by norm_num) (by norm_num) lambda_pos
  have hmajor := ht.const_mul (24 * (Real.sqrt 2 + 1))
  apply hmajor.mono'
  · have hc : Continuous (fun s => Real.exp (-lambda * s) * leadingForcing ψ s) := by
      unfold leadingForcing
      fun_prop
    exact hc.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < s := hs
    change |Real.exp (-lambda * s) * leadingForcing ψ s| ≤
      24 * (Real.sqrt 2 + 1) * (s * Real.exp (-lambda * s))
    rw [abs_mul, abs_of_pos (Real.exp_pos _), leadingForcing, abs_mul,
      abs_of_nonneg (show 0 ≤ 24 * s by positivity)]
    calc
      _ ≤ Real.exp (-lambda * s) * (24 * s * (Real.sqrt 2 + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trig_factor_bound ψ s)
          (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring

theorem norm_weightedPrimitive_le (ψ s : ℝ) (hs : 0 ≤ s) :
    ‖weightedPrimitive ψ s‖ ≤ Real.exp (-lambda * s) * (12 * s + 2 * Real.sqrt 2 + 2) := by
  have hlin : |-12 * s - 2 * Real.sqrt 2| = 12 * s + 2 * Real.sqrt 2 := by
    rw [abs_of_nonpos (by nlinarith [Real.sqrt_nonneg 2])]
    ring
  have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * ψ - 2 * s))
    (show 0 ≤ 12 * s + 2 * Real.sqrt 2 by positivity)
  have hb : |(-12 * s - 2 * Real.sqrt 2) * Real.cos (2 * ψ - 2 * s) -
      2 * Real.sin (2 * ψ - 2 * s)| ≤ 12 * s + 2 * Real.sqrt 2 + 2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, hlin, abs_mul]
    norm_num
    nlinarith [Real.abs_sin_le_one (2 * ψ - 2 * s)]
  rw [weightedPrimitive, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

/-- The actual antiderivative tends to zero, with oscillations controlled by
proved trigonometric bounds and positive exponential decay. -/
theorem weightedPrimitive_tendsto_zero (ψ : ℝ) :
    Tendsto (weightedPrimitive ψ) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => s * Real.exp (-lambda * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lambda lambda_pos
  have he : Tendsto (fun s : ℝ => Real.exp (-lambda * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 lambda lambda_pos
  have hmajor := (ht.const_mul 12).add (he.const_mul (2 * Real.sqrt 2 + 2))
  simp only [mul_zero, add_zero] at hmajor
  apply squeeze_zero_norm' _ hmajor
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (norm_weightedPrimitive_le ψ s hs).trans_eq (by ring)

/-- The exact signed coefficient H(ψ), including its phase signs and λ=2√2. -/
theorem weighted_leadingForcing_integral (ψ : ℝ) :
    (∫ s in Ioi 0, Real.exp (-lambda * s) * leadingForcing ψ s) = H ψ := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hasDerivAt_weightedPrimitive ψ s) (weighted_leadingForcing_integrable ψ)
    (weightedPrimitive_tendsto_zero ψ)
  simpa only [weightedPrimitive_zero, zero_sub, neg_neg] using h

end EulerLean.Vortex.SignedCoefficient
