import EulerLean.Patch.WeightedWienerSpace
import EulerLean.Patch.WienerConvolution
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Continuous bilinear weighted convolution

For a weight at least one which is submultiplicative, actual infinite
coefficient convolution defines a continuous complex-bilinear map on the
complete weighted coefficient space. Absolute summability of every row
and of the weighted output is proved before the linearity and norm claims.
The operator norm is at most one.

This is the coefficient algebra estimate used on source PDF pages83--84.
It does not identify pointwise products of reconstructed Fourier series,
assert a contour equation, or supply a solution of that equation. No ring
or unital algebra instance is assigned here.
-/

noncomputable section
namespace EulerLean.Patch.WeightedWienerAlgebra

open WeightedWienerSpace WienerConvolution

variable {G : Type*}

theorem coefficients_add (w : G → ℝ) (x y : Space G) :
    coefficients w (x + y) = coefficients w x + coefficients w y := by
  funext n
  exact (coefficientCLM w n).map_add x y

theorem coefficients_smul (w : G → ℝ) (c : ℂ) (x : Space G) :
    coefficients w (c • x) = c • coefficients w x := by
  funext n
  exact (coefficientCLM w n).map_smul c x

theorem coefficients_injective {w : G → ℝ} (hw : ∀ n, 0 < w n) :
    Function.Injective (coefficients w) := by
  intro x y h
  apply lp.ext
  funext n
  have he := congrFun h n
  exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hw n).ne')) he

variable [AddMonoid G] (w : G → ℝ) (hw : ∀ n, 1 ≤ w n)
  (hsub : ∀ a b, w (a + b) ≤ w a * w b)

include hw hsub in
theorem summable_rows (x y : Space G) (n : G) :
    Summable (fun p : (fun q : G × G => q.1 + q.2) ⁻¹' {n} =>
      coefficients w x p.1.1 * coefficients w y p.1.2) :=
  (weighted_algebra_bound w hw hsub _ _
    (summable_coefficients (fun n => zero_lt_one.trans_le (hw n)) x)
    (summable_coefficients (fun n => zero_lt_one.trans_le (hw n)) y)).1 n

def multiply (x y : Space G) : Space G :=
  ofCoefficients (fun n => zero_lt_one.trans_le (hw n))
    (convolution (coefficients w x) (coefficients w y))
    (weighted_algebra_bound w hw hsub _ _
      (summable_coefficients (fun n => zero_lt_one.trans_le (hw n)) x)
      (summable_coefficients (fun n => zero_lt_one.trans_le (hw n)) y)).2.1

theorem coefficients_multiply (x y : Space G) :
    coefficients w (multiply w hw hsub x y) =
      convolution (coefficients w x) (coefficients w y) :=
  coefficients_ofCoefficients _ _ _

theorem norm_multiply_le (x y : Space G) :
    ‖multiply w hw hsub x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hp := fun n => zero_lt_one.trans_le (hw n)
  rw [norm_eq_weighted_sum hp, coefficients_multiply,
    norm_eq_weighted_sum hp x, norm_eq_weighted_sum hp y]
  exact (weighted_algebra_bound w hw hsub _ _
    (summable_coefficients hp x) (summable_coefficients hp y)).2.2

theorem multiply_add_left (x x' y : Space G) :
    multiply w hw hsub (x + x') y =
      multiply w hw hsub x y + multiply w hw hsub x' y := by
  apply coefficients_injective (fun n => zero_lt_one.trans_le (hw n))
  rw [coefficients_add, coefficients_multiply, coefficients_multiply,
    coefficients_multiply, coefficients_add]
  funext n
  simp only [convolution_eq_fiber_tsum, Pi.add_apply]
  simp_rw [add_mul]
  exact (summable_rows w hw hsub x y n).tsum_add (summable_rows w hw hsub x' y n)

theorem multiply_add_right (x y y' : Space G) :
    multiply w hw hsub x (y + y') =
      multiply w hw hsub x y + multiply w hw hsub x y' := by
  apply coefficients_injective (fun n => zero_lt_one.trans_le (hw n))
  rw [coefficients_add, coefficients_multiply, coefficients_multiply,
    coefficients_multiply, coefficients_add]
  funext n
  simp only [convolution_eq_fiber_tsum, Pi.add_apply]
  simp_rw [mul_add]
  exact (summable_rows w hw hsub x y n).tsum_add (summable_rows w hw hsub x y' n)

theorem multiply_smul_left (c : ℂ) (x y : Space G) :
    multiply w hw hsub (c • x) y = c • multiply w hw hsub x y := by
  apply coefficients_injective (fun n => zero_lt_one.trans_le (hw n))
  rw [coefficients_smul, coefficients_multiply, coefficients_multiply, coefficients_smul]
  funext n
  simp only [convolution_eq_fiber_tsum, Pi.smul_apply, smul_eq_mul]
  simpa only [smul_eq_mul, mul_assoc] using
    (summable_rows w hw hsub x y n).tsum_const_smul c

theorem multiply_smul_right (c : ℂ) (x y : Space G) :
    multiply w hw hsub x (c • y) = c • multiply w hw hsub x y := by
  apply coefficients_injective (fun n => zero_lt_one.trans_le (hw n))
  rw [coefficients_smul, coefficients_multiply, coefficients_multiply, coefficients_smul]
  funext n
  simp only [convolution_eq_fiber_tsum, Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑' p : (fun q : G × G => q.1 + q.2) ⁻¹' {n},
        c * (coefficients w x p.1.1 * coefficients w y p.1.2) := by
      apply tsum_congr
      intro p
      ring
    _ = _ := (summable_rows w hw hsub x y n).tsum_const_smul c

def convolutionLinear : Space G →ₗ[ℂ] Space G →ₗ[ℂ] Space G :=
  LinearMap.mk₂ ℂ (multiply w hw hsub)
    (multiply_add_left w hw hsub) (multiply_smul_left w hw hsub)
    (multiply_add_right w hw hsub) (multiply_smul_right w hw hsub)

def convolutionCLM : Space G →L[ℂ] Space G →L[ℂ] Space G :=
  (convolutionLinear w hw hsub).mkContinuous₂ 1
    (fun x y => by simpa only [convolutionLinear, LinearMap.mk₂_apply, one_mul]
      using norm_multiply_le w hw hsub x y)

theorem convolutionCLM_apply (x y : Space G) :
    convolutionCLM w hw hsub x y = multiply w hw hsub x y := rfl

theorem coefficients_convolutionCLM (x y : Space G) :
    coefficients w (convolutionCLM w hw hsub x y) =
      convolution (coefficients w x) (coefficients w y) :=
  coefficients_multiply w hw hsub x y

theorem norm_convolutionCLM_le : ‖convolutionCLM w hw hsub‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end EulerLean.Patch.WeightedWienerAlgebra
