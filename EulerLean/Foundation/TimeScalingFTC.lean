import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Actual integrable rates and primitives under a positive time change

The normalized rate contains the full scalar T. Both genuine temporal
integrability and the original primitive are recovered before using FTC.
-/

namespace EulerLean.TimeScalingFTC

open Set MeasureTheory

theorem integrable_original {T : ℝ} (hT : 0 < T) {g gn : ℝ → ℝ}
    (hgn : Integrable gn ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hscale : ∀ t, gn t = T * g (T * t)) :
    Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hni := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hgn
  have heq (s : ℝ) : gn (T⁻¹ * s) = T * g s := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  have hi : IntervalIntegrable (fun s => T * g s) volume 0 T := by
    simpa only [heq, div_inv_eq_mul, zero_mul, one_mul] using hni.comp_mul_left (c := T⁻¹)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
  simpa only [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] using hi.const_mul T⁻¹

theorem integral_original {T : ℝ} (hT : 0 < T) {g gn : ℝ → ℝ}
    (hscale : ∀ t, gn t = T * g (T * t)) (s : ℝ) :
    (∫ t in 0..s / T, gn t) = ∫ t in 0..s, g t := by
  have hmul : T * (s / T) = s := by field_simp
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul]
  change T • (∫ t in 0..s / T, g (T * t)) = _
  simpa only [mul_zero, hmul] using
    intervalIntegral.smul_integral_comp_mul_left g T (a := 0) (b := s / T)

end EulerLean.TimeScalingFTC
