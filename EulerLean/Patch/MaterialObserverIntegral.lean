/-
Literal observer integrals of ORIGINAL AE radial tags, source3.19.
A genuine globally continuous auxiliary field agrees with the original
field on the closed2eta carrier. The SAME small chart gives actual carrier
bounds; both physical and core weighted integrabilities are derived before
the true affine Jacobian identity and AE congruence identify the original
observer error. No global continuity of the original field, assigned mean,
unitmass/centroid oracle, transport or observer bound is input. In the
material application the auxiliary field is the actually constructed
smooth compact physical stream field from the SAME source path.
-/
import EulerLean.Patch.WienerPhysicalCentroid
import EulerLean.Patch.RadialExteriorAveragingError

noncomputable section
namespace EulerLean.Patch.MaterialObserverIntegral
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology
local notation "E"=>Space ℤ

theorem error_eq {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (g:E) (hg:‖g‖≤1/64) (b:Plane)
    {μ:Plane→ℝ} {V F:Plane→Plane} (hF:Continuous F)
    (he:∀x∈Metric.closedBall b (2*η),F x=V x)
    (hμ:μ=ᵐ[volume] TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (coordinate hρ g))):
    Integrable (fun x:Plane=>μ x • V x) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (coordinate hρ g)) y • V (b+η • y)) volume ∧
    (∫x:Plane,μ x • V x)-V b=RadialExteriorAveragingError.error η V b
      (WienerAreaChartGeometry.radialCoefficients hρ g):=by
  let R:=WienerRadialChart.radius hρ (coordinate hρ g)
  have hR:Continuous R:=(WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hB (θ:ℝ):R θ≤2:=(WienerRadiusGeometry.radius_bounds hρ g hg θ).2
  have hAffine:=WienerPhysicalCentroid.weighted_affine hη hR hB b hF
  have hPhys:(fun x:Plane=>μ x • V x)=ᵐ[volume]
      fun x=>TranslatedRadialDensityPath.density η b R x • F x:=by
    filter_upwards [hμ] with x hx
    rw [hx]
    by_cases hxb:x∈Metric.closedBall b (2*η)
    · rw [he x hxb]
    · have hz:TranslatedRadialDensityPath.density η b R x=0:=
        WienerPhysicalCentroid.physical_carrier hη hB b x (by simpa only [mul_comm η 2] using hxb)
      rw [hz,zero_smul,zero_smul]
  have hCore:(fun y:Plane=>RadialAreaCentroid.density R y • F (b+η • y))=ᵐ[volume]
      fun y=>RadialAreaCentroid.density R y • V (b+η • y):=by
    filter_upwards [] with y
    by_cases hy:y∈Metric.closedBall (0:Plane) 2
    · have hx:b+η • y∈Metric.closedBall b (2*η):=by
        rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
        rw [Metric.mem_closedBall,dist_zero_right] at hy
        nlinarith only [mul_le_mul_of_nonneg_left hy hη.le]
      rw [he _ hx]
    · have hz:RadialAreaCentroid.density R y=0:=RadialPatchMeanContinuity.density_zero_outside hB hy
      rw [hz,zero_smul,zero_smul]
  refine ⟨hAffine.1.congr hPhys.symm,hAffine.2.1.congr hCore,?_⟩
  change (∫x:Plane,μ x • V x)-V b=(∫y:Plane,RadialAreaCentroid.density R y • V (b+η • y))-V b
  rw [integral_congr_ae hPhys,hAffine.2.2,integral_congr_ae hCore]

end EulerLean.Patch.MaterialObserverIntegral
