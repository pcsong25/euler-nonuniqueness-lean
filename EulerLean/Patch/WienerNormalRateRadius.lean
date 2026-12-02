/-
The physical normal-rate high payload is compatible with the SAME actual
Galerkin limit's radius-zero coefficient right side. Actual contractive
radius and order CLMs retain physical coefficients. Small fixed-point
uniqueness identifies the SAME selected charts. Genuine weaker-radius W2
summability is derived from the actual order-two state, not assumed for
the shape. The actual exterior Taylor/Fourier identity identifies the
forcing. No weighted-space identification or RHS-compatibility oracle
is an input; this is fixed-state calculus, not a time evolution theorem.
-/
import EulerLean.Patch.WienerNormalTimeIdentification

noncomputable section
namespace EulerLean.Patch.WienerNormalRateRadius
open Set Filter Metric MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerRadiusRestriction WienerChartRadiusCompatibility WienerGalerkinLimitGeometry
open WienerAreaChartGeometry WienerAreaChartRegularity
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "E" => Space ℤ

def state {ρ σ : ℝ} (hrs : ρ≤σ) (z : E) : E :=
  radiusOperator hrs 1 (WienerOrderRestriction.operator σ 1 z)

theorem second_order {ρ σ : ℝ} (hrs : ρ≤σ) (z : E) :
    Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (state hrs z) m‖) := by
  unfold state
  rw [physical_coefficients_radiusOperator,WienerOrderRestriction.physical_coefficients]
  exact (summable_coefficients (weight_pos σ 2) z).of_nonneg_of_le
    (fun m=>mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
    (fun m=>mul_le_mul_of_nonneg_right (weight_mono hrs 2 m) (norm_nonneg _))

theorem rhs_compatible {ρ σ : ℝ} (hρ : 0≤ρ) (hσ : 0≤σ) (hrs : ρ≤σ) (hρmax : ρ≤1/4)
    (z : E) (hz : ‖WienerOrderRestriction.operator σ 1 z‖≤1/64)
    (hgl : low (WienerOrderRestriction.operator σ 1 z)=0)
    (hgr : WienerReality.reality (WienerOrderRestriction.operator σ 1 z)=WienerOrderRestriction.operator σ 1 z)
    {S : Set Plane} (hS : IsOpen S) {V : Plane→Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ) (m : ℤ) :
    (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (state hrs z)) m+
      ChartAreaNormalRemainder.reducedCoefficients hρ ε (state hrs z) m+
      WienerSourceNormalRate.forcing hρ η V b (state hrs z) m else 0)=
      if 2≤|(m:ℝ)| then WienerGalerkinRhsConvergence.rhs hσ η ε V b z m else 0 := by
  let G := WienerOrderRestriction.operator σ 1 z
  let g := state hrs z
  have hg : ‖g‖≤1/64 := (norm_radius_le hrs G).trans hz
  have hglow : low g=0 := preserves_high hrs G hgl
  have hgreal : WienerReality.reality g=g := preserves_reality hrs G hgr
  have hcoef : coefficients (weight ρ 1) g=coefficients (weight 0 1) (toBase hσ z) := by
    rw [physical_coefficients]
    exact (physical_coefficients_radiusOperator hrs 1 G).trans
      (WienerOrderRestriction.physical_coefficients σ 1 z)
  have hrad : radialCoefficients hρ g=radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hσ z) :=
    (physical_radial_coefficients hρ hσ hrs G hz).trans
      (WienerPositiveRadiusGeometry.same_radial_coefficients hσ z hz).symm
  have hN : ChartAreaNormalRemainder.reducedCoefficients hρ ε g=
      ChartAreaNormalRemainder.reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hσ z) := by
    unfold ChartAreaNormalRemainder.reducedCoefficients ChartAreaNormalRemainder.fullCoefficients
    rw [hrad]
  have hF : WienerSourceNormalRate.forcing hρ η V b g m=
      WienerExteriorCoefficientLimit.coefficient (by norm_num : (0:ℝ)≤0) η V b (toBase hσ z) m := by
    change RadialExteriorSeries.forcingCoefficients (ExteriorTaylorCoefficients.normalizedCoefficient η V b)
      (radialCoefficients hρ g) m= _
    have hf := RadialExteriorSeriesValue.actual_fourier_coefficients hρ hρmax g hg hglow hgreal
      (second_order hrs z) hS hV hdiv hcurl hR hball hA hη hηR m
    change _=fourierCoeff (fun θ:AddCircle (2*Real.pi)=>
      (RadialExteriorOperator.areaNormal η V b (radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hσ z)) θ:ℂ)) m
    rw [←hrad]
    exact hf.symm
  apply congrArg (fun a:ℂ=>if 2≤|(m:ℝ)| then a else 0)
  change diagonal ε (coefficients (weight ρ 1) g) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ ε g m+WienerSourceNormalRate.forcing hρ η V b g m=_
  rw [hcoef,hN,hF]
  rfl

end EulerLean.Patch.WienerNormalRateRadius
