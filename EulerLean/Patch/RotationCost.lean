import EulerLean.Foundation.IntegratedGronwall
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Actual rotation-cost bookkeeping and uniform quadratic Gronwall bound

Source: the supplied budget (3.12), PDF page 24, and its use after (7.4),
page 77. Every source norm/cost path has genuine a.e. measurability before
nonnegative budget domination proves its integrability. Actual AC of the
rotation supplies its continuity. Only the budget and the instantaneous
rotation bound are used; no integral of the rotation itself is introduced.
The last theorem is generic analytic bookkeeping, not a PDE or concentration
existence assertion. Its actual differential bound must be discharged.
-/

noncomputable section
namespace EulerLean.Patch.RotationCost

open Set Filter MeasureTheory
open scoped Topology

def cost (A B W Ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  B t + W t + |deriv Ω t| + |Ω t| * A t

def budget (A B H W Ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  A t + B t + H t + (H t) ^ 2 + |deriv Ω t| + W t

/-- Every component is genuinely integrable before the source budget is
split. Measurability cannot be inferred merely from a measurable sum. -/
theorem budget_components_integrable {A B H W Ω : ℝ → ℝ} {S : ℝ}
    (hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hW : AEStronglyMeasurable W ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hA0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ A t)
    (hB0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ B t)
    (hH0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ H t)
    (hW0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ W t)
    (hi : Integrable (budget A B H W Ω) ((volume : Measure ℝ).restrict (Icc 0 S))) :
    Integrable A ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable B ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable H ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun t => (H t) ^ 2) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun t => |deriv Ω t|) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable W ((volume : Measure ℝ).restrict (Icc 0 S)) := by
  have hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)),
      A t ≤ budget A B H W Ω t ∧ B t ≤ budget A B H W Ω t ∧
      H t ≤ budget A B H W Ω t ∧ (H t) ^ 2 ≤ budget A B H W Ω t ∧
      |deriv Ω t| ≤ budget A B H W Ω t ∧ W t ≤ budget A B H W Ω t := by
    filter_upwards [hA0, hB0, hH0, hW0] with t ha hb hh hw
    dsimp only [budget]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (H t), abs_nonneg (deriv Ω t)]
  exact ⟨hi.mono_nonneg hA hA0 (hbound.mono fun _ ht => ht.1),
    hi.mono_nonneg hB hB0 (hbound.mono fun _ ht => ht.2.1),
    hi.mono_nonneg hH hH0 (hbound.mono fun _ ht => ht.2.2.1),
    hi.mono_nonneg (hH.pow 2) (Eventually.of_forall fun t => sq_nonneg (H t))
      (hbound.mono fun _ ht => ht.2.2.2.1),
    hi.mono_nonneg (aestronglyMeasurable_deriv Ω _).norm
      (Eventually.of_forall fun t => abs_nonneg (deriv Ω t))
      (hbound.mono fun _ ht => ht.2.2.2.2.1),
    hi.mono_nonneg hW hW0 (hbound.mono fun _ ht => ht.2.2.2.2.2)⟩

/-- The source budget controls the actual rotation cost uniformly in the
elapsed time S, using the assumed instantaneous bound on |Ω|. -/
theorem cost_integrable_and_integral_bound {A B H W Ω : ℝ → ℝ} {S C0 : ℝ}
    (hS : 0 ≤ S) (hΩ : AbsolutelyContinuousOnInterval Ω 0 S) (hC0 : 0 ≤ C0)
    (hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hW : AEStronglyMeasurable W ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hA0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ A t)
    (hB0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ B t)
    (hH0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ H t)
    (hW0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ W t)
    (hi : Integrable (budget A B H W Ω) ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hΩbound : ∀ t ∈ Icc (0 : ℝ) S, |Ω t| ≤ C0)
    (hbudget : (∫ t in 0..S, budget A B H W Ω t) ≤ C0) :
    Integrable (cost A B W Ω) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ cost A B W Ω t) ∧
      ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ (∫ s in 0..t, cost A B W Ω s) ∧
        (∫ s in 0..t, cost A B W Ω s) ≤ (1 + C0) * C0 := by
  obtain ⟨hAi, hBi, _, _, hDi, hWi⟩ :=
    budget_components_integrable hA hB hH hW hA0 hB0 hH0 hW0 hi
  have hΩcont : ContinuousOn Ω (Icc (0 : ℝ) S) := by
    simpa only [uIcc_of_le hS] using hΩ.continuousOn
  have hΩm := hΩcont.aestronglyMeasurable (μ := (volume : Measure ℝ)) measurableSet_Icc
  have hΩabs : AEStronglyMeasurable (fun t => |Ω t|) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    by simpa only [Real.norm_eq_abs] using hΩm.norm
  have hΩA : Integrable (fun t => |Ω t| * A t) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    hAi.bdd_mul hΩabs (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa only [Real.norm_eq_abs, abs_abs] using hΩbound t ht)
  have hci : Integrable (cost A B W Ω) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    ((hBi.add hWi).add hDi).add hΩA
  have hc0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ cost A B W Ω t := by
    filter_upwards [hA0, hB0, hW0] with t ha hb hw
    exact add_nonneg (add_nonneg (add_nonneg hb hw) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) ha)
  have hcle : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)),
      cost A B W Ω t ≤ (1 + C0) * budget A B H W Ω t := by
    filter_upwards [hA0, hB0, hH0, hW0, ae_restrict_mem measurableSet_Icc] with t ha hb hh hw ht
    have hprod := mul_le_mul_of_nonneg_right (hΩbound t ht) ha
    have hbd : B t + W t + |deriv Ω t| ≤ budget A B H W Ω t := by
      dsimp only [budget]
      nlinarith [sq_nonneg (H t)]
    have hab : A t ≤ budget A B H W Ω t := by
      dsimp only [budget]
      nlinarith [sq_nonneg (H t), abs_nonneg (deriv Ω t)]
    have hhprod := mul_le_mul_of_nonneg_left hab hC0
    dsimp only [cost]
    nlinarith
  have hcii : IntervalIntegrable (cost A B W Ω) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hci
  have hfull : (∫ t in 0..S, cost A B W Ω t) ≤ (1 + C0) * C0 := by
    calc
      _ ≤ ∫ t in 0..S, (1 + C0) * budget A B H W Ω t :=
        intervalIntegral.integral_mono_ae_restrict hS hcii
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr (hi.const_mul _)) hcle
      _ = (1 + C0) * ∫ t in 0..S, budget A B H W Ω t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by linarith)
  refine ⟨hci, hc0, fun t ht => ⟨?_, ?_⟩⟩
  · exact intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hc0.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  · exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (hc0.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))) hcii).trans hfull

/-- An ACTUAL AC energy with its proved a.e. derivative and integrated
nonnegative cost has a uniform quadratic bound. The small coefficient is
only bounded by one; the bound is independent of the elapsed interval S. -/
theorem quadratic_bound_of_integrated_cost {Q q k : ℝ → ℝ} {S η Cinit C1 C2 e K : ℝ}
    (hS : 0 ≤ S) (hQ : AbsolutelyContinuousOnInterval Q 0 S)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt Q (q t) t)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hk0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ k t)
    (hCinit : 0 ≤ Cinit) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hQ0 : |Q 0| ≤ Cinit * η ^ 2) (hK : (∫ s in 0..S, k s) ≤ K)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      |q t| ≤ k t * (C1 * η ^ 2 + C2 * e * |Q t|)) :
    Integrable q ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ t ∈ Icc (0 : ℝ) S,
        |Q t| ≤ (Cinit + C1 * K) * Real.exp (C2 * K) * η ^ 2 := by
  obtain ⟨hqi, hg⟩ := IntegratedGronwall.abs_le_integrated_cost_of_hasDerivAt hS hQ hq hk hk0
    (mul_nonneg hC1 (sq_nonneg η)) (mul_nonneg hC2 he0) hbound
  have hki : IntervalIntegrable k volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hk
  have hK0 : 0 ≤ K :=
    (intervalIntegral.integral_nonneg_of_ae_restrict hS hk0).trans hK
  refine ⟨hqi, fun t ht => ?_⟩
  have hI0 : 0 ≤ ∫ s in 0..t, k s := intervalIntegral.integral_nonneg_of_ae_restrict ht.1
    (hk0.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  have hIK : (∫ s in 0..t, k s) ≤ K :=
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (hk0.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))) hki).trans hK
  have heI : e * (∫ s in 0..t, k s) ≤ K :=
    (mul_le_of_le_one_left hI0 he1).trans hIK
  have hfac : |Q 0| + C1 * η ^ 2 * (∫ s in 0..t, k s) ≤ (Cinit + C1 * K) * η ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hIK (mul_nonneg hC1 (sq_nonneg η))
    nlinarith
  have hexp : Real.exp (C2 * e * (∫ s in 0..t, k s)) ≤ Real.exp (C2 * K) := by
    apply Real.exp_le_exp.mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left heI hC2
  calc
    |Q t| ≤ (|Q 0| + C1 * η ^ 2 * (∫ s in 0..t, k s)) *
        Real.exp (C2 * e * (∫ s in 0..t, k s)) := hg t ht
    _ ≤ ((Cinit + C1 * K) * η ^ 2) * Real.exp (C2 * K) :=
      mul_le_mul hfac hexp (Real.exp_pos _).le
        (mul_nonneg (add_nonneg hCinit (mul_nonneg hC1 hK0)) (sq_nonneg η))
    _ = _ := by ring

end EulerLean.Patch.RotationCost
