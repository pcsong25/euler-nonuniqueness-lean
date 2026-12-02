import EulerLean.Patch.IntegratedAdaptedTimeCost
import EulerLean.Patch.SublinearMomentRateIntegrability

/-!
# The source budget closes actual adapted-moment rate integrability

Source: (3.12) and (7.7), PDF pp.24,78--79. The literal coefficients are
f=C*eta*(1+eta*H) and g=C*k, where k is the unchanged actual time cost.
The true source budget supplies their L1 certificates before any moment
equation is used. Prefix bounds retain the forcing outside a future
Gronwall exponential and bound the linear cost independently of elapsed
time under the original T <= eta^(-1/2) guard.

The second theorem uses only CLOSED moment continuity, genuine local
rate L1 on compact interior intervals, and the actual selected-time
source inequality. It derives global L1 of the SAME rate without assuming
moment AC, a moment derivative, a transport identity or rate measurability.
Actual transport/local scalar producers discharge those intermediate
inputs separately. No PDE or support-bootstrap conclusion is asserted.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedMomentSourceBudget

open Set Filter MeasureTheory
open scoped Topology

/-- Genuine source coefficient L1, positivity and all-prefix bounds. -/
theorem coefficients {A B H W Ω : ℝ → ℝ} {T η C C0 : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1) (hTη : T ≤ η ^ (-1 / 2 : ℝ))
    (hC : 0 ≤ C) (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) (hC0 : 0 ≤ C0)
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
    let f := fun t => C * η * (1 + η * H t)
    let g := fun t => C * k t
    Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (∫ s in 0..t, H s) ∧
        (∫ s in 0..t, H s) ≤ C0 ∧ 0 ≤ (∫ s in 0..t, k s) ∧
        (∫ s in 0..t, k s) ≤ (1 + C0) ^ 2) ∧
      Integrable f ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ f t) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ g t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (∫ s in 0..t, f s) ∧
        (∫ s in 0..t, f s) ≤ C * η * (t + η * C0) ∧
        0 ≤ (∫ s in 0..t, g s) ∧ (∫ s in 0..t, g s) ≤ C * (1 + C0) ^ 2 := by
  let k := fun t => ActualAdaptedTimeCost.cost η (A t) (B t) (H t) (W t) (Ω t) (deriv Ω t)
  let f := fun t => C * η * (1 + η * H t)
  let g := fun t => C * k t
  have hc := IntegratedAdaptedTimeCost.cost_integrable_and_integral_bound hT hη hη1 hTη
    hΩ hC0 hA hB hH hW hA0 hB0 hH0 hW0 hi hΩbound hbudget
  have hHi : Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (RotationCost.budget_components_integrable hA hB hH hW hA0 hB0 hH0 hW0 hi).2.2.1
  have hfi : Integrable f ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    ((integrable_const (1 : ℝ)).add (hHi.const_mul η)).const_mul (C * η)
  have hgi : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)) := hc.1.const_mul C
  have hf0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ f t := by
    filter_upwards [hH0] with t ht
    dsimp only [f]
    positivity
  have hg0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ g t :=
    hc.2.1.mono fun t ht => mul_nonneg hC ht
  have hHle : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      H t ≤ RotationCost.budget A B H W Ω t := by
    filter_upwards [hA0, hB0, hW0] with t ha hb hw
    dsimp only [RotationCost.budget]
    nlinarith [sq_nonneg (H t), abs_nonneg (deriv Ω t)]
  have hHfull : (∫ t in 0..T, H t) ≤ C0 :=
    (intervalIntegral.integral_mono_ae_restrict hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hHi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi) hHle).trans hbudget
  have hHb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 ≤ (∫ s in 0..t, H s) ∧ (∫ s in 0..t, H s) ≤ C0 := by
    refine ⟨intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hH0.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))), ?_⟩
    exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (hH0.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hHi)).trans hHfull
  have hkb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 ≤ (∫ s in 0..t, k s) ∧ (∫ s in 0..t, k s) ≤ (1 + C0) ^ 2 := by
    refine ⟨(hc.2.2 t ht).1, (hc.2.2 t ht).2.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hη.le hη1 (by norm_num : (0 : ℝ) ≤ 3 / 2))
      (show 0 ≤ 1 + C0 by linarith)
    nlinarith
  refine ⟨hHi, hc.1, hc.2.1, fun t ht => ⟨(hHb t ht).1, (hHb t ht).2,
    (hkb t ht).1, (hkb t ht).2⟩, hfi, hgi, hf0, hg0, ?_⟩
  intro t ht
  have hSub : uIcc 0 t ⊆ uIcc (0 : ℝ) T := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2
  have hfi' := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hHi).mono_set hSub
  have hfEq : (∫ s in 0..t, f s) = C * η * (t + η * ∫ s in 0..t, H s) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hfi'.const_mul η),
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  refine ⟨intervalIntegral.integral_nonneg_of_ae_restrict ht.1
    (hf0.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))), ?_,
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1
    (hg0.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))), ?_⟩
  · rw [hfEq]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hHb t ht).2 hη.le)) (mul_nonneg hC hη.le)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hkb t ht).2 hC

/-- The genuine source budget and selected-time (7.7) close L1 of the
original rate BEFORE any moment AC/FTC theorem is invoked. -/
theorem integrable_rate {A B H W Ω q m : ℝ → ℝ} {T η C C0 : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1) (hTη : T ≤ η ^ (-1 / 2 : ℝ))
    (hC : 0 ≤ C) (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) (hC0 : 0 ≤ C0)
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
    (hbudget : (∫ t in 0..T, RotationCost.budget A B H W Ω t) ≤ C0)
    (hm : ContinuousOn m (Icc (0 : ℝ) T))
    (hLocal : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ Ioo (0 : ℝ) T, s < t →
      Integrable q ((volume : Measure ℝ).restrict (Icc s t)))
    (hBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      |q t| ≤ C * η * (1 + η * H t) * m t ^ (7 / 8 : ℝ) +
        C * ActualAdaptedTimeCost.cost η (A t) (B t) (H t) (W t) (Ω t) (deriv Ω t) * m t) :
    Integrable q ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  obtain ⟨_, _, _, _, hf, hg, _, _, _⟩ := coefficients hT hη hη1 hTη hC hΩ hC0
    hA hB hH hW hA0 hB0 hH0 hW0 hi hΩbound hbudget
  exact SublinearMomentRateIntegrability.integrable_rate hLocal hm hf hg hBound

end EulerLean.Patch.AdaptedMomentSourceBudget
