/-
Genuine available-strip restart state, source PDF86--87. Actual weighted
summability of the SAME physical coefficients first constructs an element
of the available-radius lp model. Its norm is the actual weighted sum.
Downward restriction agrees with the original smaller-radius state by
coefficient injectivity, and real/high constraints transfer through that
identity. Selected-chart compatibility then proves literal physical
initial-density equality. No right inverse CLM, reverse continuity,
larger-radius path, endpoint jet or analytic continuation is inferred.
-/
import EulerLean.Patch.WienerSlowPhysicalEvolution

noncomputable section
namespace EulerLean.Patch.WienerAvailableRadiusState
open Set MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerRadiusRestriction WienerChartRadiusCompatibility
local notation "E"=>Space ℤ

theorem exists_state {ρ κ M:ℝ} (hρ:0≤ρ) (hrk:ρ≤κ) (g:E)
    (hReal:WienerReality.reality g=g) (hHigh:low g=0)
    (hSum:Summable (fun m=>weight κ 1 m*‖coefficients (weight ρ 1) g m‖))
    (hBound:wienerNorm κ 1 (coefficients (weight ρ 1) g)≤M) (hM:M≤1/64):
    ∃G:E,coefficients (weight κ 1) G=coefficients (weight ρ 1) g ∧
      radiusOperator hrk 1 G=g ∧ ‖G‖≤M ∧ WienerReality.reality G=G ∧ low G=0 ∧
      ∀(η:ℝ) (b:Plane),WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk) η b G=
        WienerSlowPhysicalEvolution.initialDensity hρ η b g:=by
  let G:E:=ofCoefficients (weight_pos κ 1) (coefficients (weight ρ 1) g) hSum
  have hCoeff:coefficients (weight κ 1) G=coefficients (weight ρ 1) g:=
    coefficients_ofCoefficients (weight_pos κ 1) _ hSum
  have hDown:radiusOperator hrk 1 G=g:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    rw [physical_coefficients_radiusOperator,hCoeff]
  have hNorm:‖G‖≤M:=by
    rw [norm_eq_wienerNorm,hCoeff]
    exact hBound
  have hReality:WienerReality.reality G=G:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos κ 1)
    have hh:radiusOperator hrk 1 (WienerReality.reality G)=radiusOperator hrk 1 G:=by
      rw [reality_commute,hDown,hReal]
    simpa only [physical_coefficients_radiusOperator] using
      congrArg (coefficients (weight ρ 1)) hh
  have hLow:low G=0:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos κ 1)
    have hh:radiusOperator hrk 1 (low G)=radiusOperator hrk 1 (0:E):=by
      rw [low_commute,hDown,hHigh,map_zero]
    simpa only [physical_coefficients_radiusOperator] using
      congrArg (coefficients (weight ρ 1)) hh
  refine ⟨G,hCoeff,hDown,hNorm,hReality,hLow,?_⟩
  intro η b
  have hi:=WienerSlowPhysicalEvolution.initialDensity_radius hρ (hρ.trans hrk) hrk η b G
    (hNorm.trans hM)
  rw [hDown] at hi
  exact hi.symm

end EulerLean.Patch.WienerAvailableRadiusState
