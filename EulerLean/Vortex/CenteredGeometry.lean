import EulerLean.Vortex.PointVortex
import EulerLean.Vortex.ChartBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Centered normalized four-vortex geometry

The dimensionless offset is ξ = χ/d. The normalized labeled points are
ξ/2±z and −ξ/2±w, as in Section 2.1, PDF pages 11–12.
The reusable quantitative lemmas use explicit geometric hypotheses. The final
source-box theorem derives those hypotheses from the proved scalar and complex
reconstruction bounds, and applies them to the actual reconstructed fourtuple.
-/

noncomputable section

namespace EulerLean.Vortex.CenteredGeometry

/-- The actual normalized fourtuple with its same-sign midpoint offset. -/
def points (ξ z w : Plane) : Fin 4 → Plane :=
  ![ξ / 2 + z, ξ / 2 - z, -ξ / 2 + w, -ξ / 2 - w]

theorem points_centered (ξ z w : Plane) :
    points ξ z w 0 + points ξ z w 1 + points ξ z w 2 + points ξ z w 3 = 0 := by
  change (ξ / 2 + z) + (ξ / 2 - z) + (-ξ / 2 + w) + (-ξ / 2 - w) = 0
  ring

theorem points_sum (ξ z w : Plane) : ∑ i : Fin 4, points ξ z w i = 0 := by
  simp only [Fin.sum_univ_succ, points, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  ring

theorem points_centroid (ξ z w : Plane) :
    centroid (points ξ z w 0) (points ξ z w 1) (points ξ z w 2) (points ξ z w 3) = 0 := by
  rw [centroid, points_centered, zero_div]

theorem points_midpointOffset (ξ z w : Plane) :
    midpointOffset (points ξ z w 0) (points ξ z w 1) (points ξ z w 2) (points ξ z w 3) = ξ := by
  change ((ξ / 2 + z) + (ξ / 2 - z) - (-ξ / 2 + w) - (-ξ / 2 - w)) / 2 = ξ
  ring

theorem points_positive_half_separation (ξ z w : Plane) :
    (points ξ z w 0 - points ξ z w 1) / 2 = z := by
  change ((ξ / 2 + z) - (ξ / 2 - z)) / 2 = z
  ring

theorem points_negative_half_separation (ξ z w : Plane) :
    (points ξ z w 2 - points ξ z w 3) / 2 = w := by
  change ((-ξ / 2 + w) - (-ξ / 2 - w)) / 2 = w
  ring

/-- The centered affine part of the chart has an actual inverse. -/
theorem points_recover_centered (y : Fin 4 → Plane)
    (hy : y 0 + y 1 + y 2 + y 3 = 0) :
    points (midpointOffset (y 0) (y 1) (y 2) (y 3))
      ((y 0 - y 1) / 2) ((y 2 - y 3) / 2) = y := by
  funext i
  fin_cases i
  · change midpointOffset (y 0) (y 1) (y 2) (y 3) / 2 + (y 0 - y 1) / 2 = y 0
    unfold midpointOffset
    linear_combination -1 / 4 * hy
  · change midpointOffset (y 0) (y 1) (y 2) (y 3) / 2 - (y 0 - y 1) / 2 = y 1
    unfold midpointOffset
    linear_combination -1 / 4 * hy
  · change -midpointOffset (y 0) (y 1) (y 2) (y 3) / 2 + (y 2 - y 3) / 2 = y 2
    unfold midpointOffset
    linear_combination -1 / 4 * hy
  · change -midpointOffset (y 0) (y 1) (y 2) (y 3) / 2 - (y 2 - y 3) / 2 = y 3
    unfold midpointOffset
    linear_combination -1 / 4 * hy

theorem half_offset_norm_le {ξ : Plane} (hξ : ‖ξ‖ ≤ 1 / 16) : ‖ξ / 2‖ ≤ 1 / 32 := by
  rw [norm_div]
  norm_num
  linarith

theorem norm_add_le_two {a z : Plane} (ha : ‖a‖ ≤ 1 / 32) (hz : ‖z‖ ≤ 3 / 2) :
    ‖a + z‖ ≤ 2 := by
  have := norm_add_le a z
  linarith

theorem norm_sub_le_two {a z : Plane} (ha : ‖a‖ ≤ 1 / 32) (hz : ‖z‖ ≤ 3 / 2) :
    ‖a - z‖ ≤ 2 := by
  have := norm_sub_le a z
  linarith

/-- Uniform point-size bound under the stated radius and offset estimates. -/
theorem points_norm_le {ξ z w : Plane} (hξ : ‖ξ‖ ≤ 1 / 16)
    (hz : ‖z‖ ≤ 3 / 2) (hw : ‖w‖ ≤ 3 / 2) (i : Fin 4) : ‖points ξ z w i‖ ≤ 2 := by
  have hhalf := half_offset_norm_le hξ
  have hneghalf : ‖-ξ / 2‖ ≤ 1 / 32 := by simpa only [neg_div, norm_neg] using hhalf
  fin_cases i
  · exact norm_add_le_two hhalf hz
  · exact norm_sub_le_two hhalf hz
  · exact norm_add_le_two hneghalf hw
  · exact norm_sub_le_two hneghalf hw

/-- Reverse triangle inequality leaves room for the full normalized offset. -/
theorem half_le_norm_perturbation {ξ a : Plane} (hξ : ‖ξ‖ ≤ 1 / 16) (ha : 3 / 4 ≤ ‖a‖) :
    1 / 2 ≤ ‖ξ + a‖ := by
  have htri := norm_sub_norm_le a (-ξ)
  simp only [norm_neg, sub_neg_eq_add] at htri
  rw [add_comm a ξ] at htri
  linarith

theorem half_le_norm_sub_perturbation {ξ a : Plane} (hξ : ‖ξ‖ ≤ 1 / 16) (ha : 3 / 4 ≤ ‖a‖) :
    1 / 2 ≤ ‖ξ - a‖ := by
  have hn : 3 / 4 ≤ ‖-a‖ := by simpa only [norm_neg] using ha
  simpa only [sub_eq_add_neg] using half_le_norm_perturbation hξ hn

/-- Genuine pair separation from same-sign and cross-distance input bounds. -/
theorem points_pair_separation {ξ z w : Plane} (hξ : ‖ξ‖ ≤ 1 / 16)
    (hz : 1 / 2 ≤ ‖2 * z‖) (hw : 1 / 2 ≤ ‖2 * w‖)
    (hm : 3 / 4 ≤ ‖z - w‖) (hp : 3 / 4 ≤ ‖z + w‖)
    (i j : Fin 4) (hij : i ≠ j) : 1 / 2 ≤ ‖points ξ z w i - points ξ z w j‖ := by
  have h01 : 1 / 2 ≤ ‖points ξ z w 0 - points ξ z w 1‖ := by
    convert hz using 1
    congr 1
    change (ξ / 2 + z) - (ξ / 2 - z) = 2 * z
    ring
  have h23 : 1 / 2 ≤ ‖points ξ z w 2 - points ξ z w 3‖ := by
    convert hw using 1
    congr 1
    change (-ξ / 2 + w) - (-ξ / 2 - w) = 2 * w
    ring
  have h02 : 1 / 2 ≤ ‖points ξ z w 0 - points ξ z w 2‖ := by
    convert half_le_norm_perturbation hξ hm using 1
    congr 1
    change (ξ / 2 + z) - (-ξ / 2 + w) = ξ + (z - w)
    ring
  have h03 : 1 / 2 ≤ ‖points ξ z w 0 - points ξ z w 3‖ := by
    convert half_le_norm_perturbation hξ hp using 1
    congr 1
    change (ξ / 2 + z) - (-ξ / 2 - w) = ξ + (z + w)
    ring
  have h12 : 1 / 2 ≤ ‖points ξ z w 1 - points ξ z w 2‖ := by
    convert half_le_norm_sub_perturbation hξ hp using 1
    congr 1
    change (ξ / 2 - z) - (-ξ / 2 + w) = ξ - (z + w)
    ring
  have h13 : 1 / 2 ≤ ‖points ξ z w 1 - points ξ z w 3‖ := by
    convert half_le_norm_sub_perturbation hξ hm using 1
    congr 1
    change (ξ / 2 - z) - (-ξ / 2 - w) = ξ - (z - w)
    ring
  have h10 : 1 / 2 ≤ ‖points ξ z w 1 - points ξ z w 0‖ := h01.trans_eq (norm_sub_rev _ _)
  have h20 : 1 / 2 ≤ ‖points ξ z w 2 - points ξ z w 0‖ := h02.trans_eq (norm_sub_rev _ _)
  have h30 : 1 / 2 ≤ ‖points ξ z w 3 - points ξ z w 0‖ := h03.trans_eq (norm_sub_rev _ _)
  have h21 : 1 / 2 ≤ ‖points ξ z w 2 - points ξ z w 1‖ := h12.trans_eq (norm_sub_rev _ _)
  have h31 : 1 / 2 ≤ ‖points ξ z w 3 - points ξ z w 1‖ := h13.trans_eq (norm_sub_rev _ _)
  have h32 : 1 / 2 ≤ ‖points ξ z w 3 - points ξ z w 2‖ := h23.trans_eq (norm_sub_rev _ _)
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
          | exact h10 | exact h20 | exact h30 | exact h21 | exact h31 | exact h32

/-- The centered normalized configuration reconstructed from the source coordinates. -/
def configuration (A U V θ : ℝ) (ξ : Plane) : Fin 4 → Plane :=
  points ξ (Reconstruction.fromSaddle A U V θ).1 (Reconstruction.fromSaddle A U V θ).2

/-- The actual point-size and separation bounds asserted on the source box (2.5).
They are invariant under arbitrary common rotation, so no orientation-width
hypothesis is required for these geometric conclusions. -/
theorem source_box_geometry (A U V θ : ℝ) (ξ : Plane)
    (hA : |A - 1| ≤ 1 / 16) (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16)
    (hξ : ‖ξ‖ ≤ 1 / 16) :
    (∑ i : Fin 4, configuration A U V θ ξ i) = 0 ∧
      (∀ i : Fin 4, ‖configuration A U V θ ξ i‖ ≤ 2) ∧
      (∀ i j : Fin 4, i ≠ j →
        1 / 2 ≤ ‖configuration A U V θ ξ i - configuration A U V θ ξ j‖) := by
  obtain ⟨hz, hw, h2z, h2w, hm, hp⟩ := ChartBounds.fromSaddle_pair_bounds A U V θ hA hU hV
  unfold configuration
  exact ⟨points_sum _ _ _, fun i => points_norm_le hξ hz hw i,
    fun i j hij => points_pair_separation hξ h2z h2w hm hp i j hij⟩

end EulerLean.Vortex.CenteredGeometry
