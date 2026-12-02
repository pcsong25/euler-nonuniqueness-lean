/-
Original physical self-field differences at an actual Fourier strip.
This selected-slice leaf covers exactly orders0,1,2 of source (3.18),
whose full statement permits every nonnegative integer order. The target
strip may lie ABOVE or BELOW the stored coefficient model. Genuine
weighted difference summability is required before comparison of sums.
Restriction to min(base,target) keeps the SAME literal radial patches;
physical coefficient identities then compare the true norm with the
original target weighted sum. Both original singular rows are L1 before
actual velocity/Jacobian/Hessian estimates. No derivative estimate,
centroid equality, transport, or dynamic comparison is supplied.
-/
import EulerLean.Patch.SameCenteredMaterialVelocityDifference
import EulerLean.Patch.WienerChartRadiusCompatibility

noncomputable section
namespace EulerLean.Patch.SameCenteredWeightedVelocityDifference
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart CircularMultiplier
open WienerRadiusRestriction WienerChartRadiusCompatibility
open scoped Topology
local notation "E"=>Space ℤ

theorem bounds_of_ae_charts {ρ β a:ℝ} (hρ:0≤ρ) (hβ:0≤β) (ha:0<a) (Γ:ℝ)
    (b₁ b₂ b x:Plane) (hfar:4*a≤‖x-b‖) (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgHigh:WienerProjections.low g=0) (hgReal:WienerReality.reality g=g)
    (hhHigh:WienerProjections.low h=0) (hhReal:WienerReality.reality h=h)
    (hSum:Summable (fun m=>weight β 1 m*‖coefficients (weight ρ 1) (g-h) m‖))
    {μ ν:Plane→ℝ}
    (hμ:μ=ᵐ[volume] TranslatedRadialDensityPath.density a b₁
      (WienerRadialChart.radius hρ (coordinate hρ g)))
    (hν:ν=ᵐ[volume] TranslatedRadialDensityPath.density a b₂
      (WienerRadialChart.radius hρ (coordinate hρ h))):
    let u:Plane→Plane:=fun z=>canonicalVelocity (fun y=>Γ*μ y) (z+b₁-b)-
      canonicalVelocity (fun y=>Γ*ν y) (z+b₂-b)
    let D:=wienerNorm β 1 (coefficients (weight ρ 1) (g-h))
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x+b₁-b-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • kernel (x+b₂-b-y)) volume ∧
    DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
    ‖u x‖≤|Γ| *(4224*a^2/‖x-b‖^3)*D ∧
    ‖fderiv ℝ u x‖≤|Γ| *(4224*a^2/‖x-b‖^4)*D ∧
    ‖fderiv ℝ (fderiv ℝ u) x‖≤|Γ| *(8448*a^2/‖x-b‖^5)*D:=by
  let α:=min ρ β
  have hα:0≤α:=le_min hρ hβ
  have har:α≤ρ:=min_le_left _ _
  have hab:α≤β:=min_le_right _ _
  let G:E:=radiusOperator har 1 g
  let H:E:=radiusOperator har 1 h
  have hG:‖G‖≤1/64:=(norm_radius_le har g).trans hg
  have hH:‖H‖≤1/64:=(norm_radius_le har h).trans hh
  have hDG:coefficients (weight α 1) (G-H)=coefficients (weight ρ 1) (g-h):=by
    rw [show G-H=radiusOperator har 1 (g-h) from (map_sub _ _ _).symm,
      physical_coefficients_radiusOperator]
  have hDS:Summable (fun m=>weight α 1 m*‖coefficients (weight ρ 1) (g-h) m‖):=by
    rw [←hDG]
    exact summable_coefficients (weight_pos α 1) (G-H)
  have hNorm:‖G-H‖≤wienerNorm β 1 (coefficients (weight ρ 1) (g-h)):=by
    rw [norm_eq_wienerNorm,hDG]
    exact hDS.tsum_le_tsum (fun m=>mul_le_mul_of_nonneg_right (weight_mono hab 1 m) (norm_nonneg _)) hSum
  have hμG:μ=ᵐ[volume] TranslatedRadialDensityPath.density a b₁
      (WienerRadialChart.radius hα (coordinate hα G)):=by
    change μ=ᵐ[volume] TranslatedRadialDensityPath.density a b₁
      (FourierRadialConstraints.profile (WienerAreaChartGeometry.radialCoefficients hα G))
    rw [physical_radial_coefficients hα hρ har g hg]
    exact hμ
  have hνH:ν=ᵐ[volume] TranslatedRadialDensityPath.density a b₂
      (WienerRadialChart.radius hα (coordinate hα H)):=by
    change ν=ᵐ[volume] TranslatedRadialDensityPath.density a b₂
      (FourierRadialConstraints.profile (WienerAreaChartGeometry.radialCoefficients hα H))
    rw [physical_radial_coefficients hα hρ har h hh]
    exact hν
  have hb:=SameCenteredMaterialVelocityDifference.bounds_of_ae_charts hα ha Γ b₁ b₂ b x hfar G H hG hH
    (preserves_high har g hgHigh) (preserves_reality har g hgReal)
    (preserves_high har h hhHigh) (preserves_reality har h hhReal) hμG hνH
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,?_,?_,?_⟩
  · exact hb.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))
  · exact hb.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))
  · exact hb.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))

end EulerLean.Patch.SameCenteredWeightedVelocityDifference
