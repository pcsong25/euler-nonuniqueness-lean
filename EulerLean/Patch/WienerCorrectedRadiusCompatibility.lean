/-
The ACTUAL positive corrected state and material residual are invariant
under genuine analytic-radius restriction, source PDF87 moving strips.
The audited selected-chart fixed-point uniqueness gives the SAME physical
radial coefficients. Therefore the literal self array, original exterior
Fourier integral and disk-subtracted residual agree pointwise. The true
material forcing and its actual coefficient derivative are radius-free.

Physical coefficient equality, rather than equality of weighted lp
coordinates, identifies the corrected state. All statements retain the
original material density, center, exterior, circulation and core clock.
They apply at each selected smaller radius; no reverse restriction,
higher-order smallness, time jet of a reweighted path, or global-time
radius range is assumed or asserted.
-/
import EulerLean.Patch.WienerChartRadiusCompatibility
import EulerLean.Patch.MaterialCorrectedDynamics

noncomputable section
namespace EulerLean.Patch.WienerCorrectedRadiusCompatibility
open Set WeightedWienerSpace CircularMultiplier WienerRadiusRestriction
local notation "E"=>Space ℤ

section Fixed
variable {β σ:ℝ} (hβ:0≤β) (hσ:0≤σ) (hrs:β≤σ)

theorem reduced (ε:ℝ) (g:E) (hg:‖g‖≤1/64):
    ChartAreaNormalRemainder.reducedCoefficients hβ ε (radiusOperator hrs 1 g)=
      ChartAreaNormalRemainder.reducedCoefficients hσ ε g:=by
  unfold ChartAreaNormalRemainder.reducedCoefficients ChartAreaNormalRemainder.fullCoefficients
  rw [WienerChartRadiusCompatibility.physical_radial_coefficients hβ hσ hrs g hg]

theorem change (η:ℝ) (V:Plane→Plane) (b:Plane) (g:E) (hg:‖g‖≤1/64):
    WienerActualForcingCorrection.change hβ η V b (radiusOperator hrs 1 g)=
      WienerActualForcingCorrection.change hσ η V b g:=by
  unfold WienerActualForcingCorrection.change
  rw [WienerChartRadiusCompatibility.physical_radial_coefficients hβ hσ hrs g hg]

theorem residual (η ε:ℝ) (V:Plane→Plane) (b:Plane) (g:E) (hg:‖g‖≤1/64):
    WienerActualForcingCorrection.residual hβ η ε V b (radiusOperator hrs 1 g)=
      WienerActualForcingCorrection.residual hσ η ε V b g:=by
  unfold WienerActualForcingCorrection.residual
  rw [reduced hβ hσ hrs ε g hg,change hβ hσ hrs η V b g hg]

theorem state_coefficients (ε:ℝ) (g:E) (f:ℤ→ℂ):
    CircularForcingCorrection.state ε (coefficients (weight β 1) (radiusOperator hrs 1 g)) f=
      CircularForcingCorrection.state ε (coefficients (weight σ 1) g) f:=by
  rw [physical_coefficients_radiusOperator]

theorem corrected_residual (η ε:ℝ) (V:Plane→Plane) (b:Plane) (g:E) (hg:‖g‖≤1/64) (d:ℤ→ℂ):
    WienerActualForcingCorrection.residual hβ η ε V b (radiusOperator hrs 1 g)+inverse ε d=
      WienerActualForcingCorrection.residual hσ η ε V b g+inverse ε d:=by
  rw [residual hβ hσ hrs η ε V b g hg]

theorem material_state (η ε:ℝ) (g:ℝ→E) (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ) (s:ℝ):
    MaterialCorrectedDynamics.state β η ε (fun t=>radiusOperator hrs 1 (g t)) V μ s=
      MaterialCorrectedDynamics.state σ η ε g V μ s:=by
  unfold MaterialCorrectedDynamics.state
  exact state_coefficients hrs ε (g s) (MaterialDiskForcingTime.forcing η V μ s)

theorem material_remainder (η ε:ℝ) (g:ℝ→E) (c:ℝ→Plane)
    (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ) (s:ℝ) (hg:‖g s‖≤1/64):
    MaterialCorrectedDynamics.remainder hβ η ε (fun t=>radiusOperator hrs 1 (g t)) c V μ s=
      MaterialCorrectedDynamics.remainder hσ η ε g c V μ s:=by
  unfold MaterialCorrectedDynamics.remainder
  exact corrected_residual hβ hσ hrs η ε (V (η^2*s)) (c s) (g s) hg _

end Fixed

end EulerLean.Patch.WienerCorrectedRadiusCompatibility
