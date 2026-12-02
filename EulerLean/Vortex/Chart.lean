import EulerLean.Vortex.Shape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The scalar inverse of the intrinsic chart

Source: equation (2.4), PDF page 12. These are the positive-root radial
and arcsine angular inverses. Reconstruction of the actual complex vortices,
the full centered chart and its uniform derivative bounds are separate obligations.
-/

noncomputable section

namespace EulerLean.Vortex

/-- The positive root q₀ in (2.4); unrelated to the Lebesgue exponent. -/
def inverseRadiusRatio (X : ℝ) : ℝ := (X + Real.sqrt (X ^ 2 + 4)) / 2

def inverseRadius (A X : ℝ) : ℝ := A * inverseRadiusRatio X ^ 2

def inverseAngle (X Y : ℝ) : ℝ := Real.pi / 2 + Real.arcsin (Y / inverseRadiusRatio X)

theorem inverseRadiusRatio_pos (X : ℝ) : 0 < inverseRadiusRatio X := by
  have hs : -X < Real.sqrt (X ^ 2 + 4) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  unfold inverseRadiusRatio
  linarith

theorem inverseRadiusRatio_quadratic (X : ℝ) :
    inverseRadiusRatio X ^ 2 - X * inverseRadiusRatio X = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ X ^ 2 + 4 by positivity)
  unfold inverseRadiusRatio
  nlinarith

theorem inverseRadius_pos (A X : ℝ) (hA : 0 < A) : 0 < inverseRadius A X :=
  mul_pos hA (pow_pos (inverseRadiusRatio_pos X) 2)

theorem sqrt_mul_inverseRadius (A X : ℝ) (hA : 0 < A) :
    Real.sqrt (A * inverseRadius A X) = A * inverseRadiusRatio X := by
  rw [inverseRadius, show A * (A * inverseRadiusRatio X ^ 2) =
    (A * inverseRadiusRatio X) ^ 2 by ring]
  exact Real.sqrt_sq (mul_pos hA (inverseRadiusRatio_pos X)).le

theorem sqrt_inverseRadius_div (A X : ℝ) (hA : 0 < A) :
    Real.sqrt (inverseRadius A X / A) = inverseRadiusRatio X := by
  have heq : inverseRadius A X / A = inverseRadiusRatio X ^ 2 := by
    unfold inverseRadius
    field_simp
  rw [heq, Real.sqrt_sq (inverseRadiusRatio_pos X).le]

/-- The radial inverse recovers X exactly, with no smallness assumption on X. -/
theorem shapeX_inverse (A X : ℝ) (hA : 0 < A) :
    shapeX A (inverseRadius A X) = X := by
  rw [shapeX, sqrt_mul_inverseRadius A X hA]
  apply (div_eq_iff (mul_ne_zero (ne_of_gt hA) (ne_of_gt (inverseRadiusRatio_pos X)))).mpr
  unfold inverseRadius
  linear_combination A * inverseRadiusRatio_quadratic X

/-- The angular inverse recovers Y on the actual arcsine domain. -/
theorem shapeY_inverse (A X Y : ℝ) (hA : 0 < A)
    (hY : |Y| ≤ inverseRadiusRatio X) :
    shapeY A (inverseRadius A X) (inverseAngle X Y) = Y := by
  have hq := inverseRadiusRatio_pos X
  have hlo : -1 ≤ Y / inverseRadiusRatio X := by
    apply (le_div_iff₀ hq).mpr
    simpa only [neg_one_mul] using (abs_le.mp hY).1
  have hhi : Y / inverseRadiusRatio X ≤ 1 := (div_le_one hq).mpr (abs_le.mp hY).2
  unfold shapeY inverseAngle
  rw [sqrt_inverseRadius_div A X hA,
    show Real.pi / 2 + Real.arcsin (Y / inverseRadiusRatio X) - Real.pi / 2 =
      Real.arcsin (Y / inverseRadiusRatio X) by ring,
    Real.sin_arcsin hlo hhi]
  field_simp

/-- The small saddle rectangle lies strictly inside the angular inverse domain. -/
theorem small_chart_inverse_domain (U V : ℝ) (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    |(V - U) / 2| < inverseRadiusRatio ((U + V) / 2) := by
  have hU' := abs_le.mp hU
  have hV' := abs_le.mp hV
  have hs : (2 : ℝ) ≤ Real.sqrt (((U + V) / 2) ^ 2 + 4) := by
    have h := Real.sqrt_le_sqrt
      (show (2 : ℝ) ^ 2 ≤ ((U + V) / 2) ^ 2 + 4 by nlinarith [sq_nonneg ((U + V) / 2)])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hq : (31 : ℝ) / 32 ≤ inverseRadiusRatio ((U + V) / 2) := by
    unfold inverseRadiusRatio
    linarith
  have hy : |(V - U) / 2| ≤ (1 : ℝ) / 16 := by
    apply abs_le.mpr
    constructor <;> linarith
  linarith

/-- The scalar inverse in (2.4) recovers both labeled saddle coordinates. -/
theorem saddle_coordinates_inverse (A U V : ℝ) (hA : 0 < A)
    (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    let X := (U + V) / 2
    let Y := (V - U) / 2
    shapeU A (inverseRadius A X) (inverseAngle X Y) = U ∧
      shapeV A (inverseRadius A X) (inverseAngle X Y) = V := by
  dsimp
  have hy := shapeY_inverse A ((U + V) / 2) ((V - U) / 2) hA
    (small_chart_inverse_domain U V hU hV).le
  simp only [shapeU, shapeV, shapeX_inverse A ((U + V) / 2) hA, hy]
  constructor <;> ring

end EulerLean.Vortex
