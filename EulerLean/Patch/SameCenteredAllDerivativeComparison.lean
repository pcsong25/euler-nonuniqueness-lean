/-
All derivative orders of ORIGINAL recentered AE radial tags, source3.18.
Genuine target weighted summability first compares the actual high-mode
norm after restriction to min(base,target), without identifying different
weighted spaces. The SAMEphysicalprofiles and globalpointwise canonical
recenter identities give BOTH original singular rows L1 before transferring
all REAL iterated Frechet derivatives. No velocity/derivative/all-order
estimate, samecenter, transport or dynamical comparison is input.
-/
import EulerLean.Patch.SameCenteredWeightedVelocityDifference
import EulerLean.Patch.SameCenteredAllDerivativeBounds

noncomputable section
namespace EulerLean.Patch.SameCenteredAllDerivativeComparison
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
      (WienerRadialChart.radius hρ (coordinate hρ h))) (n:ℕ):
    let u:Plane→Plane:=fun z=>canonicalVelocity (fun y=>Γ*μ y) (z+b₁-b)-
      canonicalVelocity (fun y=>Γ*ν y) (z+b₂-b)
    let D:=wienerNorm β 1 (coefficients (weight ρ 1) (g-h))
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x+b₁-b-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • kernel (x+b₂-b-y)) volume ∧
    ContDiffAt ℝ (⊤:ℕ∞) u x ∧
    ‖iteratedFDeriv ℝ n u x‖≤SameCenteredAllDerivativeBounds.derivativeConstant n*
      |Γ| *a^2/‖x-b‖^(n+3)*D:=by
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
  have hRG:Continuous (WienerRadialChart.radius hα (coordinate hα G)):=
    (WienerAreaChartGeometry.contDiff_one_radius hα G).continuous
  have hRH:Continuous (WienerRadialChart.radius hα (coordinate hα H)):=
    (WienerAreaChartGeometry.contDiff_one_radius hα H).continuous
  have hRefG:=SameCenteredMaterialVelocityDifference.recentered_eq ha hRG b₁ b hμG Γ
  have hRefH:=SameCenteredMaterialVelocityDifference.recentered_eq ha hRH b₂ b hνH Γ
  have hE:(fun z:Plane=>canonicalVelocity (fun y=>Γ*μ y) (z+b₁-b)-
      canonicalVelocity (fun y=>Γ*ν y) (z+b₂-b))=SameCenteredAllDerivativeBounds.field hα a Γ b G H:=by
    funext z
    rw [(hRefG z).2,(hRefH z).2]
    rfl
  have hA:=SameCenteredAllDerivativeBounds.all_orders hα ha Γ b G H hG hH
    (preserves_high har g hgHigh) (preserves_reality har g hgReal)
    (preserves_high har h hhHigh) (preserves_reality har h hhReal) hfar n
  refine ⟨(hRefG x).1,(hRefH x).1,?_,?_⟩
  · rw [hE]
    exact hA.1
  · rw [hE]
    exact hA.2.trans (mul_le_mul_of_nonneg_left hNorm (by
      unfold SameCenteredAllDerivativeBounds.derivativeConstant
      positivity))

end EulerLean.Patch.SameCenteredAllDerivativeComparison
