import EulerLean.Vortex.Reconstruction
import EulerLean.Vortex.ShapeDynamics

/-!
# Scalar bounds for the source chart

Source: the explicit box (2.5), PDF page12. These verified rational margins
prepare the actual component bounds and separation. All are uniform in the
common orientation, physical scale and finite cutoff, none of which is an input.
-/

namespace EulerLean.Vortex.ChartBounds

open Reconstruction

theorem linear_saddle_bounds (U V : ℝ) (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    |(U + V) / 2| ≤ (1 : ℝ) / 16 ∧ |(V - U) / 2| ≤ (1 : ℝ) / 16 := by
  have hu := abs_le.mp hU
  have hv := abs_le.mp hV
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem inverseRadiusRatio_bounds (X : ℝ) (hX : |X| ≤ 1 / 16) :
    (31 : ℝ) / 32 ≤ inverseRadiusRatio X ∧ inverseRadiusRatio X ≤ (17 : ℝ) / 16 := by
  have hx := abs_le.mp hX
  have hslo : (2 : ℝ) ≤ Real.sqrt (X ^ 2 + 4) := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ X ^ 2 + 4 by nlinarith [sq_nonneg X])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hx2 : X ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (1 : ℝ) / 16 - X by linarith)
      (show 0 ≤ X + (1 : ℝ) / 16 by linarith)]
  have hshi : Real.sqrt (X ^ 2 + 4) ≤ (33 : ℝ) / 16 := by
    have h := Real.sqrt_le_sqrt (show X ^ 2 + 4 ≤ ((33 : ℝ) / 16) ^ 2 by nlinarith)
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33 / 16)] using h
  unfold inverseRadiusRatio
  constructor <;> linarith

theorem inverseRadius_bounds (A X : ℝ) (hA : |A - 1| ≤ 1 / 16) (hX : |X| ≤ 1 / 16) :
    (7 : ℝ) / 8 ≤ inverseRadius A X ∧ inverseRadius A X ≤ (5 : ℝ) / 4 := by
  have ha := abs_le.mp hA
  have hq := inverseRadiusRatio_bounds X hX
  have hq0 := (inverseRadiusRatio_pos X).le
  have hAlo : (15 : ℝ) / 16 ≤ A := by linarith
  have hAhi : A ≤ (17 : ℝ) / 16 := by linarith
  have hqlo : ((31 : ℝ) / 32) ^ 2 ≤ inverseRadiusRatio X ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.1)
      (show 0 ≤ inverseRadiusRatio X + (31 : ℝ) / 32 by linarith)]
  have hqhi : inverseRadiusRatio X ^ 2 ≤ ((17 : ℝ) / 16) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.2)
      (show 0 ≤ (17 : ℝ) / 16 + inverseRadiusRatio X by linarith)]
  have hlo := mul_le_mul hAlo hqlo (sq_nonneg ((31 : ℝ) / 32)) (by linarith : 0 ≤ A)
  have hhi := mul_le_mul hAhi hqhi (sq_nonneg (inverseRadiusRatio X))
    (by norm_num : (0 : ℝ) ≤ 17 / 16)
  unfold inverseRadius
  constructor <;> nlinarith

theorem radialSum_le_seven_fourths (A R : ℝ) (hA : |A - 1| ≤ 1 / 16)
    (hR : (7 : ℝ) / 8 ≤ R ∧ R ≤ (5 : ℝ) / 4) : radialSum A R ≤ (7 : ℝ) / 4 := by
  have ha := abs_le.mp hA
  have ha2 : A ^ 2 ≤ ((17 : ℝ) / 16) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (17 : ℝ) / 16 - A by linarith)
      (show 0 ≤ (17 : ℝ) / 16 + A by linarith)]
  have hr2 : R ^ 2 ≤ ((5 : ℝ) / 4) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR.2)
      (show 0 ≤ (5 : ℝ) / 4 + R by linarith)]
  have h := Real.sqrt_le_sqrt (show A ^ 2 + R ^ 2 ≤ ((7 : ℝ) / 4) ^ 2 by nlinarith)
  simpa only [radialSum, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)] using h

theorem radii_bounds (A R : ℝ) (hA : |A - 1| ≤ 1 / 16)
    (hR : (7 : ℝ) / 8 ≤ R ∧ R ≤ (5 : ℝ) / 4) :
    ((1 : ℝ) / 4 ≤ positiveRadius A R ∧ positiveRadius A R ≤ (3 : ℝ) / 2) ∧
      ((1 : ℝ) / 4 ≤ negativeRadius A R ∧ negativeRadius A R ≤ (3 : ℝ) / 2) := by
  have ha := abs_le.mp hA
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith [hR.1]
  have hS0 : 0 ≤ radialSum A R := Real.sqrt_nonneg _
  have hs := radialSum_le_seven_fourths A R hA hR
  have hp0 := (positiveRadius_pos A R hA0).le
  have hn0 := (negativeRadius_pos A R hR0).le
  have hp2 := positiveRadius_sq A R hA0
  have hn2 := negativeRadius_sq A R hR0
  have hpLo : (1 : ℝ) / 4 ≤ positiveRadius A R := by nlinarith
  have hpHi : positiveRadius A R ≤ (3 : ℝ) / 2 := by nlinarith
  have hnHi : negativeRadius A R ≤ (3 : ℝ) / 2 := by nlinarith
  have hradii := two_mul_radii A R hA0 hR0
  have hmul : 2 * positiveRadius A R * negativeRadius A R ≤ 3 * negativeRadius A R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpHi) hn0]
  have hnLo : (1 : ℝ) / 4 ≤ negativeRadius A R := by linarith [hR.1]
  exact ⟨⟨hpLo, hpHi⟩, ⟨hnLo, hnHi⟩⟩

theorem reconstructed_B_bound (A X Y θ : ℝ) (hA : |A - 1| ≤ 1 / 16)
    (hX : |X| ≤ 1 / 16) (hY : |Y| ≤ 1 / 16) :
    let R := inverseRadius A X
    let φ := inverseAngle X Y
    |Intrinsic.B (positive A R φ θ) (negative A R φ θ)| ≤ (1 : ℝ) / 8 := by
  dsimp
  have ha := abs_le.mp hA
  have hA0 : 0 < A := by linarith
  have hr := inverseRadius_bounds A X hA hX
  have hR0 := inverseRadius_pos A X hA0
  have hq := inverseRadiusRatio_bounds X hX
  have hYq : |Y| ≤ inverseRadiusRatio X := hY.trans (by linarith [hq.1])
  have hy := shapeY_inverse A X Y hA0 hYq
  rw [shapeY_eq_neg_cos, sqrt_ratio_eq A (inverseRadius A X) hA0 hR0] at hy
  have hs0 : 0 < Real.sqrt (A * inverseRadius A X) := Real.sqrt_pos.mpr (mul_pos hA0 hR0)
  have har : A * inverseRadius A X ≤ ((17 : ℝ) / 16) * (5 / 4) :=
    mul_le_mul (by linarith : A ≤ (17 : ℝ) / 16) hr.2 hR0.le (by norm_num)
  have hs : Real.sqrt (A * inverseRadius A X) ≤ (2 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show A * inverseRadius A X ≤ (2 : ℝ) ^ 2 by nlinarith)
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hb : inverseRadius A X * Real.cos (inverseAngle X Y) =
      -(Real.sqrt (A * inverseRadius A X) * Y) := by
    field_simp [ne_of_gt hs0] at hy
    simp only [mul_comm (inverseRadius A X) A] at hy
    linarith
  rw [intrinsic_B A _ _ θ hA0 hR0, hb, abs_neg, abs_mul,
    abs_of_nonneg hs0.le]
  calc
    _ ≤ 2 * ((1 : ℝ) / 16) := mul_le_mul hs hY (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem intrinsic_cross_separation (z w : Plane)
    (hA : (15 : ℝ) / 16 ≤ Intrinsic.A z w) (hB : |Intrinsic.B z w| ≤ (1 : ℝ) / 8) :
    (3 : ℝ) / 4 ≤ ‖z - w‖ ∧ (3 : ℝ) / 4 ≤ ‖z + w‖ := by
  have hb := abs_le.mp hB
  have hs : Intrinsic.A z w ≤ Intrinsic.S z w := by
    unfold Intrinsic.A Intrinsic.S
    linarith [Complex.normSq_nonneg w]
  constructor
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (norm_nonneg (z - w))).mp
    rw [← Complex.normSq_eq_norm_sq, Intrinsic.normSq_sub_eq_S_sub_B]
    linarith
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (norm_nonneg (z + w))).mp
    rw [← Complex.normSq_eq_norm_sq, Intrinsic.normSq_add_eq_S_add_B]
    linarith

theorem fromSaddle_pair_bounds (A U V θ : ℝ) (hA : |A - 1| ≤ 1 / 16)
    (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    let z := (fromSaddle A U V θ).1
    let w := (fromSaddle A U V θ).2
    ‖z‖ ≤ (3 : ℝ) / 2 ∧ ‖w‖ ≤ (3 : ℝ) / 2 ∧
      (1 : ℝ) / 2 ≤ ‖2 * z‖ ∧ (1 : ℝ) / 2 ≤ ‖2 * w‖ ∧
        (3 : ℝ) / 4 ≤ ‖z - w‖ ∧ (3 : ℝ) / 4 ≤ ‖z + w‖ := by
  have ha := abs_le.mp hA
  have hA0 : 0 < A := by linarith
  have hxy := linear_saddle_bounds U V hU hV
  have hr := inverseRadius_bounds A ((U + V) / 2) hA hxy.1
  have hR0 := inverseRadius_pos A ((U + V) / 2) hA0
  have hp := radii_bounds A (inverseRadius A ((U + V) / 2)) hA hr
  dsimp only [fromSaddle]
  rw [positive_norm, negative_norm, norm_mul, norm_mul,
    positive_norm, negative_norm]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  have hcross := intrinsic_cross_separation
    (positive A (inverseRadius A ((U + V) / 2)) (inverseAngle ((U + V) / 2) ((V - U) / 2)) θ)
    (negative A (inverseRadius A ((U + V) / 2)) (inverseAngle ((U + V) / 2) ((V - U) / 2)) θ)
    (by rw [intrinsic_A _ _ _ _ hA0 hR0]; linarith)
    (reconstructed_B_bound A ((U + V) / 2) ((V - U) / 2) θ hA hxy.1 hxy.2)
  exact ⟨hp.1.2, hp.2.2, by linarith [hp.1.1], by linarith [hp.2.1], hcross.1, hcross.2⟩

end EulerLean.Vortex.ChartBounds
