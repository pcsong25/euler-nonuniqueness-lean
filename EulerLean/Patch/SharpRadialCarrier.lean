/-
The SAME small real-area chart has its actual radius in [7/8,9/8].
This sharp carrier, proved from true reconstructed coefficient bounds,
provides the observation-ball margin for all derivative orders in3.18.
No support/radius oracle or contour evolution is used.
-/
import EulerLean.Patch.WienerPhysicalCentroid

noncomputable section
namespace EulerLean.Patch.SharpRadialCarrier
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart CircularMultiplier
local notation "E"=>Space ℤ

theorem radius_bounds {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64) (θ:ℝ):
    (7:ℝ)/8≤WienerRadialChart.radius hρ (coordinate hρ g) θ ∧
      WienerRadialChart.radius hρ (coordinate hρ g) θ≤9/8:=by
  have hc:=(FourierAnalyticTail.coefficient_C1_bounds hρ
    (WienerChartProfileConvergence.radialState hρ g) θ).2.1
  have hn:=WienerRadiusGeometry.norm_radialState hρ g hg
  have ha:=(Complex.abs_re_le_norm
    (FourierAngularDerivative.angular (coefficients (weight ρ 1) (WienerChartProfileConvergence.radialState hρ g)) θ)).trans
      (hc.trans hn)
  rw [WienerJointRadius.radius_eq_reconstruction]
  constructor <;> linarith [neg_abs_le (FourierAngularDerivative.angular
    (coefficients (weight ρ 1) (WienerChartProfileConvergence.radialState hρ g)) θ).re,
    le_abs_self (FourierAngularDerivative.angular
      (coefficients (weight ρ 1) (WienerChartProfileConvergence.radialState hρ g)) θ).re]

theorem density_zero_outside {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64) (y:Plane)
    (hy:y∉Metric.closedBall (0:Plane) (9/8:ℝ)):
    RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ g)) y=0:=
  RadialPatchMeanContinuity.density_zero_outside (fun θ=>(radius_bounds hρ g hg θ).2) hy

end EulerLean.Patch.SharpRadialCarrier
