import EulerLean.Patch.WienerRadialChart
import EulerLean.Patch.WienerLogDifference

/-!
# Higher-order tame control for the SAME physical low-mode chart

Source PDF pp.82/84. The selected low-mode correction has support only
at -1,0,1, so its actual next-order Wiener norm costs at most twice its
original norm. Applying the already proved tame difference bound gives
actual summability and the bound8*(||v||+||w||)*||v-w|| at the next order.

For the SAME physical radial shape from `WienerRadialChart`, genuine
higher-order input summability gives higher-order output summability and
the explicit additive quadratic/tame bounds. The high input need not be
small in its higher-order norm. No separate higher-order-selected chart,
contour equation, full nonlinear estimate or evolution is introduced.
-/

noncomputable section
namespace EulerLean.Patch.WienerChartTame
open WeightedWienerSpace WeightedWienerAlgebra CircularMultiplier WienerProjections
open WienerLowChart WienerLowChartStability WienerRadialChart WienerLogDifference
local notation "E" => Space ℤ

theorem chart_difference_gain {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (v w : E)
    (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16) :
    Summable (fun m => weight ρ (k + 1) m *
      ‖coefficients (weight ρ k) (chart hρ k v - chart hρ k w) m‖) ∧
      wienerNorm ρ (k + 1) (coefficients (weight ρ k) (chart hρ k v - chart hρ k w)) ≤
        8 * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  have hl : low (chart hρ k v - chart hρ k w) = chart hρ k v - chart hρ k w := by
    rw [map_sub, (chart_spec hρ k v hv).2.1, (chart_spec hρ k w hw).2.1]
  have hg := low_gain_derivative (ρ := ρ) k (chart hρ k v - chart hρ k w) hl
  refine ⟨hg.1, hg.2.trans ?_⟩
  nlinarith only [chart_tame hρ k v w hv hw]

theorem shape_second_order {ρ : ℝ} (hρ : 0 ≤ ρ) (v : E) (hv : ‖v‖ ≤ 1 / 16)
    (hs : Summable (fun m => weight ρ 2 m * ‖coefficients (weight ρ 1) v m‖)) :
    Summable (fun m => weight ρ 2 m * ‖shapeCoefficients hρ v m‖) ∧
      wienerNorm ρ 2 (shapeCoefficients hρ v) ≤
        wienerNorm ρ 2 (coefficients (weight ρ 1) v) + 4 * ‖v‖ ^ 2 := by
  have hg := chart_gain hρ 1 v hv
  have hh := weighted_add (weight ρ 2) (fun m => (weight_pos ρ 2 m).le)
    (coefficients (weight ρ 1) v) (coefficients (weight ρ 1) (chart hρ 1 v)) hs hg.1
  have he : shapeCoefficients hρ v = coefficients (weight ρ 1) v +
      coefficients (weight ρ 1) (chart hρ 1 v) := coefficients_add _ _ _
  rw [he]
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact add_le_add le_rfl hg.2

theorem shape_difference_second_order {ρ : ℝ} (hρ : 0 ≤ ρ) (v w : E)
    (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16)
    (hs : Summable (fun m => weight ρ 2 m * ‖coefficients (weight ρ 1) (v - w) m‖)) :
    Summable (fun m => weight ρ 2 m * ‖(shapeCoefficients hρ v - shapeCoefficients hρ w) m‖) ∧
      wienerNorm ρ 2 (shapeCoefficients hρ v - shapeCoefficients hρ w) ≤
        wienerNorm ρ 2 (coefficients (weight ρ 1) (v - w)) + 8 * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  have hg := chart_difference_gain hρ 1 v w hv hw
  have hh := weighted_add (weight ρ 2) (fun m => (weight_pos ρ 2 m).le)
    (coefficients (weight ρ 1) (v - w))
    (coefficients (weight ρ 1) (chart hρ 1 v - chart hρ 1 w)) hs hg.1
  have he : shapeCoefficients hρ v - shapeCoefficients hρ w =
      coefficients (weight ρ 1) (v - w) +
        coefficients (weight ρ 1) (chart hρ 1 v - chart hρ 1 w) := by
    simp only [shapeCoefficients, coefficients_add, coefficients_sub]
    abel
  rw [he]
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact add_le_add le_rfl hg.2

end EulerLean.Patch.WienerChartTame
