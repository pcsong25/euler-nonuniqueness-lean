import EulerLean.Foundation.PlaneMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Genuine local integrability of the normalized Biot–Savart kernel

Source: equation (1.1), PDF p.3, and the canonical velocity estimates in
Lemma 6.2, pp.63–64. This module concerns the actual singular kernel; it does
not assert convergence, the Euler equation, or a pressure reconstruction.
-/

namespace EulerLean

open MeasureTheory

theorem norm_kernel (z : Plane) : ‖kernel z‖ = ‖z‖⁻¹ := by
  rw [kernel_eq_I_div_conj, norm_div]
  simp

theorem measurable_kernel : Measurable kernel := by
  have hk : kernel = fun z : Plane => Complex.I / star z := by
    funext z
    exact kernel_eq_I_div_conj z
  rw [hk]
  exact measurable_const.div Complex.conjCLE.continuous.measurable

theorem norm_kernel_le_one_of_one_le {z : Plane} (hz : 1 ≤ ‖z‖) : ‖kernel z‖ ≤ 1 := by
  rw [norm_kernel]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hz
  simpa only [one_div, inv_one] using h

/-- The two-dimensional singularity 1/|x| is integrable on every finite ball. -/
theorem integrableOn_kernel_ball (r : ℝ) :
    IntegrableOn kernel (Metric.ball 0 r) (volume : Measure Plane) := by
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
    _ measurable_kernel.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    simp [norm_kernel, Real.rpow_neg_one]

theorem locallyIntegrable_kernel : LocallyIntegrable kernel (volume : Measure Plane) := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
    _ measurable_kernel.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    simp [norm_kernel, Real.rpow_neg_one]

/-- Every subcritical power of the two-dimensional singularity is locally integrable. -/
theorem integrableOn_norm_kernel_rpow {s : ℝ} (hs : s < 2) (r : ℝ) :
    IntegrableOn (fun z : Plane => ‖kernel z‖ ^ s) (Metric.ball 0 r)
      (volume : Measure Plane) := by
  have hmeas : Measurable (fun z : Plane => ‖kernel z‖ ^ s) :=
    measurable_kernel.norm.pow_const s
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := s)
    (by norm_num [Complex.finrank_real_complex])
    (by simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using hs)
    _ hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (kernel z)) s)]
    simp only [norm_kernel, Real.rpow_neg_eq_inv_rpow, one_mul]
    exact le_rfl

end EulerLean
