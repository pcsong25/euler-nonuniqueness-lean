import EulerLean.Patch.CircularMultiplier
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# A genuine complete weighted coefficient space

The Banach space is ordinary complex l1. Its physical coefficients are
obtained by dividing each coordinate by its positive weight. Every
weighted-summable sequence has the inverse embedding, and the inherited
norm equals the ACTUAL weighted infinite sum. Thus completeness comes
from the primary l1 theorem; it is not a supplied analytic assumption.
Coefficient evaluation is an actual continuous complex-linear map.

The construction works for arbitrary index types and positive weights,
including the one-angle and two-angle source Wiener weights. It does
not assert convolution estimates or existence of a contour solution.
-/

noncomputable section
namespace EulerLean.Patch.WeightedWienerSpace

open CircularMultiplier
open scoped ENNReal

abbrev Space (α : Type*) := lp (fun _ : α => ℂ) 1

def coefficients {α : Type*} (w : α → ℝ) (g : Space α) (a : α) : ℂ :=
  (w a : ℂ)⁻¹ * g a

def coefficientCLM {α : Type*} (w : α → ℝ) (a : α) : Space α →L[ℂ] ℂ :=
  (w a : ℂ)⁻¹ • lp.evalCLM ℂ (fun _ : α => ℂ) 1 a

theorem coefficientCLM_apply {α : Type*} (w : α → ℝ) (a : α) (g : Space α) :
    coefficientCLM w a g = coefficients w g a := rfl

theorem complete (α : Type*) : CompleteSpace (Space α) := inferInstance

theorem weighted_norm_coefficient {α : Type*} {w : α → ℝ}
    (hw : ∀ a, 0 < w a) (g : Space α) (a : α) :
    w a * ‖coefficients w g a‖ = ‖g a‖ := by
  simp only [coefficients, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hw a)]
  rw [← mul_assoc, mul_inv_cancel₀ (hw a).ne', one_mul]

theorem summable_coefficients {α : Type*} {w : α → ℝ}
    (hw : ∀ a, 0 < w a) (g : Space α) :
    Summable (fun a => w a * ‖coefficients w g a‖) := by
  simpa only [weighted_norm_coefficient hw, ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp g).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)

theorem norm_eq_weighted_sum {α : Type*} {w : α → ℝ}
    (hw : ∀ a, 0 < w a) (g : Space α) :
    ‖g‖ = ∑' a, w a * ‖coefficients w g a‖ := by
  simpa only [weighted_norm_coefficient hw, ENNReal.toReal_one, one_div_one, Real.rpow_one] using
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) g

def ofCoefficients {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 < w a)
    (f : α → ℂ) (hf : Summable (fun a => w a * ‖f a‖)) : Space α :=
  ⟨fun a => (w a : ℂ) * f a, by
    apply (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mpr
    apply hf.congr
    intro a
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hw a)]⟩

theorem coefficients_ofCoefficients {α : Type*} {w : α → ℝ}
    (hw : ∀ a, 0 < w a) (f : α → ℂ) (hf : Summable (fun a => w a * ‖f a‖)) :
    coefficients w (ofCoefficients hw f hf) = f := by
  funext a
  have hn : (w a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw a).ne'
  simp only [coefficients, ofCoefficients]
  exact inv_mul_cancel_left₀ hn _

theorem ofCoefficients_coefficients {α : Type*} {w : α → ℝ}
    (hw : ∀ a, 0 < w a) (g : Space α) :
    ofCoefficients hw (coefficients w g) (summable_coefficients hw g) = g := by
  apply lp.ext
  funext a
  have hn : (w a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw a).ne'
  exact mul_inv_cancel_left₀ hn _

theorem norm_eq_wienerNorm (ρ : ℝ) (k : ℕ) (g : Space ℤ) :
    ‖g‖ = wienerNorm ρ k (coefficients (weight ρ k) g) :=
  norm_eq_weighted_sum (weight_pos ρ k) g

end EulerLean.Patch.WeightedWienerSpace
