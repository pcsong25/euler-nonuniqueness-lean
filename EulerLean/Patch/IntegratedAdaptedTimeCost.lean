import EulerLean.Patch.ActualAdaptedTimeCost
import EulerLean.Patch.RotationCost
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Genuine integrated source cost without exponential growth in elapsed time

Source: PDF page 78, the coefficient before the adapted-moment calculation.
The actual scalar cost is integrated from the stated nonnegative source
budget. Its only constant-in-time error is multiplied by eta squared;
T <= eta^(-1/2) therefore bounds its integral by eta^(3/2).
No integral of |Omega| alone occurs. Application of this analytic budget
to the actual moment derivative remains a separate obligation.
-/

noncomputable section
namespace EulerLean.Patch.IntegratedAdaptedTimeCost

open Set Filter MeasureTheory
open scoped Topology

theorem squared_time_le {η T : ℝ} (hη : 0 < η) (hT : T ≤ η ^ (-1 / 2 : ℝ)) :
    η ^ 2 * T ≤ η ^ (3 / 2 : ℝ) := by
  calc
    _ ≤ η ^ 2 * η ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hT (sq_nonneg η)
    _ = η ^ ((2 : ℝ) + (-1 / 2 : ℝ)) := by rw [Real.rpow_add hη]; norm_num
    _ = _ := by congr 1; norm_num

theorem squared_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : η ^ 2 ≤ η ^ (3 / 2 : ℝ) := by
  simpa only [Real.rpow_two] using
    (Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num : (3 / 2 : ℝ) ≤ 2))

/-- Genuine cost L1 and its all-time integral bound. The source budget
and instantaneous rotation bound are exactly those already used for
quadratic concentration; no temporal moment law is assumed. -/
theorem cost_integrable_and_integral_bound {A B H W Ω : ℝ → ℝ} {T η C0 : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1) (hTη : T ≤ η ^ (-1 / 2 : ℝ))
    (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) (hC0 : 0 ≤ C0)
    (hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hW : AEStronglyMeasurable W ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hA0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t)
    (hB0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ B t)
    (hH0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t)
    (hW0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ W t)
    (hi : Integrable (RotationCost.budget A B H W Ω) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hΩbound : ∀ t ∈ Icc (0 : ℝ) T, |Ω t| ≤ C0)
    (hbudget : (∫ t in 0..T, RotationCost.budget A B H W Ω t) ≤ C0) :
    let k := fun t => ActualAdaptedTimeCost.cost η (A t) (B t) (H t) (W t) (Ω t) (deriv Ω t)
    Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (∫ s in 0..t, k s) ∧
        (∫ s in 0..t, k s) ≤ (1 + C0) * C0 + (1 + C0) * η ^ (3 / 2 : ℝ) := by
  let k := fun t => ActualAdaptedTimeCost.cost η (A t) (B t) (H t) (W t) (Ω t) (deriv Ω t)
  let err := fun t => η ^ 2 * (1 + H t + (H t) ^ 2)
  have hc := RotationCost.cost_integrable_and_integral_bound hT hΩ hC0 hA hB hH hW
    hA0 hB0 hH0 hW0 hi hΩbound hbudget
  have hcomp := RotationCost.budget_components_integrable hA hB hH hW hA0 hB0 hH0 hW0 hi
  have herr : Integrable err ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (((integrable_const (1 : ℝ)).add hcomp.2.2.1).add hcomp.2.2.2.1).const_mul (η ^ 2)
  have herr0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ err t := by
    filter_upwards [hH0] with t hh
    exact mul_nonneg (sq_nonneg η) (by positivity)
  have hki : Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)) := hc.1.add herr
  have hk0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t := by
    filter_upwards [hc.2.1, herr0] with t hct het
    exact add_nonneg hct het
  have herrLe : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      err t ≤ η ^ 2 * (1 + RotationCost.budget A B H W Ω t) := by
    filter_upwards [hA0, hB0, hW0] with t ha hb hw
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg η)
    dsimp only [RotationCost.budget]
    nlinarith [abs_nonneg (deriv Ω t)]
  have hfullErr : (∫ t in 0..T, err t) ≤ (1 + C0) * η ^ (3 / 2 : ℝ) := by
    have hmon := intervalIntegral.integral_mono_ae_restrict hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr herr)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (((integrable_const (1 : ℝ)).add hi).const_mul (η ^ 2))) herrLe
    have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T := intervalIntegrable_const
    have hbi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
    have hright : (∫ t in 0..T, η ^ 2 * (1 + RotationCost.budget A B H W Ω t)) =
        η ^ 2 * (T + ∫ t in 0..T, RotationCost.budget A B H W Ω t) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hone hbi]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    change (∫ t in 0..T, err t) ≤ ∫ t in 0..T, η ^ 2 * (1 + RotationCost.budget A B H W Ω t) at hmon
    rw [hright] at hmon
    have hB := mul_le_mul_of_nonneg_left hbudget (sq_nonneg η)
    have hη2 := mul_le_mul_of_nonneg_left (squared_le hη hη1) hC0
    nlinarith [squared_time_le hη hTη]
  have hkii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hki
  have hfull : (∫ t in 0..T, k t) ≤ (1 + C0) * C0 + (1 + C0) * η ^ (3 / 2 : ℝ) := by
    have hs : (∫ t in 0..T, k t) = (∫ t in 0..T, RotationCost.cost A B W Ω t) + ∫ t in 0..T, err t :=
      intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hc.1)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr herr)
    rw [hs]
    exact add_le_add (hc.2.2 T ⟨hT, le_rfl⟩).2 hfullErr
  refine ⟨hki, hk0, fun t ht => ⟨?_, ?_⟩⟩
  · exact intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hk0.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  · exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (hk0.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))) hkii).trans hfull

end EulerLean.Patch.IntegratedAdaptedTimeCost
