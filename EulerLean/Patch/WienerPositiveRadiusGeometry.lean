/-
The SAME physical area-chart patch at a genuinely small positive radius.
The order-two limit is lowered by an actual contractive CLM. Radius-zero
reality/high support imply their positive-radius counterparts by the
injectivity of the actual radius restriction. The proved small fixed-point
uniqueness then identifies both selected radial charts. Genuine order-two
summability is inherited from the original limit, not postulated for the
shape. No time derivative of the chart or contour transport is claimed.
-/
import EulerLean.Patch.WienerGalerkinAnalyticMargin

noncomputable section
namespace EulerLean.Patch.WienerPositiveRadiusGeometry
open CircularMultiplier WeightedWienerSpace WienerProjections WienerRadiusRestriction
open WienerGalerkinLimitGeometry WienerChartRadiusCompatibility WienerAreaChartGeometry
local notation "E" => Space ℤ

theorem radius_injective {ρ σ : ℝ} (hrs : ρ≤σ) (k : ℕ) :
    Function.Injective (radiusOperator hrs k) := by
  intro f g h
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos σ k)
  have hh := congrArg (coefficients (weight ρ k)) h
  simpa only [physical_coefficients_radiusOperator] using hh

theorem order_geometry {ρ : ℝ} (hρ : 0≤ρ) (g : E)
    (hr : WienerReality.reality (toBase hρ g)=toBase hρ g)
    (hh : low (toBase hρ g)=0) :
    WienerReality.reality (WienerOrderRestriction.operator ρ 1 g)=WienerOrderRestriction.operator ρ 1 g ∧
      low (WienerOrderRestriction.operator ρ 1 g)=0 := by
  constructor
  · apply radius_injective hρ 1
    rw [reality_commute,← WienerOrderRestriction.toBase_eq_radius,hr]
  · apply radius_injective hρ 1
    rw [low_commute,← WienerOrderRestriction.toBase_eq_radius,hh,map_zero]

theorem order_second_order (ρ : ℝ) (g : E) :
    Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) (WienerOrderRestriction.operator ρ 1 g) m‖) ∧
      wienerNorm ρ 2 (coefficients (weight ρ 1) (WienerOrderRestriction.operator ρ 1 g))=‖g‖ := by
  rw [WienerOrderRestriction.physical_coefficients]
  exact ⟨summable_coefficients (weight_pos ρ 2) g,(norm_eq_wienerNorm ρ 2 g).symm⟩

theorem same_radial_coefficients {ρ : ℝ} (hρ : 0≤ρ) (g : E)
    (hs : ‖WienerOrderRestriction.operator ρ 1 g‖≤1/64) :
    radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hρ g)=
      radialCoefficients hρ (WienerOrderRestriction.operator ρ 1 g) := by
  rw [WienerOrderRestriction.toBase_eq_radius]
  exact physical_radial_coefficients (by norm_num) hρ hρ _ hs

theorem radial_second_order {ρ : ℝ} (hρ : 0≤ρ) (g : E)
    (hs : ‖WienerOrderRestriction.operator ρ 1 g‖≤1/64)
    (hh : low (toBase hρ g)=0) :
    Summable (fun m => weight ρ 2 m*‖radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hρ g) m‖) ∧
      wienerNorm ρ 2 (radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hρ g))≤(33/8:ℝ)*‖g‖ := by
  have hhigh : low (WienerOrderRestriction.operator ρ 1 g)=0 := by
    apply radius_injective hρ 1
    rw [low_commute,← WienerOrderRestriction.toBase_eq_radius,hh,map_zero]
  rw [same_radial_coefficients hρ g hs]
  have hb := WienerAreaChartRegularity.radial_second_order hρ _ hs hhigh (order_second_order ρ g).1
  rw [(order_second_order ρ g).2] at hb
  exact hb

end EulerLean.Patch.WienerPositiveRadiusGeometry
