/-
Actual selected-chart identification from AE equality of the literal
radial patch densities, source PDF86--87 overlap matching. The genuine
positive continuous gauges identify EVERY profile angle first. Actual
summability and coefficient reality permit complex reconstruction and
Fourier recovery. The true high-area identity then recovers the original
HIGH state coefficients, preserving their physical analytic weights.
Different radii are compared by physical coefficients, never identifying
weighted coordinate types. No desired chart/transport/dynamic equality
is assumed. The same-center physical affine density wrapper keeps eta>0.
-/
import EulerLean.Patch.RadialDensityInjectivity
import EulerLean.Patch.WienerRadiusGeometry
import EulerLean.Patch.TranslatedRadialDensityPath

noncomputable section
namespace EulerLean.Patch.WienerDensityInjectivity
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerAreaChartGeometry FourierRadialConstraints FourierReconstruction
open scoped Topology
local notation "E"=>Space ℤ
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩

def circleRadius {ρ:ℝ} (hρ:0≤ρ) (g:E) (θ:Real.Angle):ℝ:=
  1+(FourierReconstruction.reconstruct (radialCoefficients hρ g) θ).re

theorem circleRadius_coe {ρ:ℝ} (hρ:0≤ρ) (g:E) (θ:ℝ):
    circleRadius hρ g θ=WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g) θ:=rfl

theorem continuous_circleRadius {ρ:ℝ} (hρ:0≤ρ) (g:E):Continuous (circleRadius hρ g):=
  continuous_const.add (Complex.continuous_re.comp (FourierReconstruction.reconstruct _).continuous)

theorem circleRadius_lower {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64) (θ:Real.Angle):
    (1:ℝ)/2≤circleRadius hρ g θ := by
  have hh:= (WienerRadiusGeometry.radius_bounds hρ g hg (Real.Angle.toReal θ)).1
  rw [←circleRadius_coe,Real.Angle.coe_toReal] at hh
  exact hh

theorem physical_coefficients_eq_of_density_ae {ρ σ:ℝ} (hρ:0≤ρ) (hσ:0≤σ)
    (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64) (hgl:low g=0) (hhl:low h=0)
    (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hEq:RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))=ᵐ[volume]
      RadialAreaCentroid.density (WienerRadialChart.radius hσ (WienerAreaChart.coordinate hσ h))):
    coefficients (weight ρ 1) g=coefficients (weight σ 1) h := by
  have hcircle:circleRadius hρ g=circleRadius hσ h:=RadialDensityInjectivity.profile_eq_of_density_ae
    (continuous_circleRadius hρ g) (continuous_circleRadius hσ h) (by norm_num : (0:ℝ)<1/2)
    (circleRadius_lower hρ g hg) (circleRadius_lower hσ h hh) hEq
  let f:=radialCoefficients hρ g
  let F:=radialCoefficients hσ h
  have hfs:Summable (fun m:ℤ=>‖f m‖):=WienerRadialChart.coefficient_summability hρ _
  have hFs:Summable (fun m:ℤ=>‖F m‖):=WienerRadialChart.coefficient_summability hσ _
  have hfR:∀m:ℤ,f (-m)=star (f m):=radial_reality hρ g hg hgr
  have hFR:∀m:ℤ,F (-m)=star (F m):=radial_reality hσ h hh hhr
  have hValue:(FourierReconstruction.reconstruct f:Real.Angle→ℂ)=FourierReconstruction.reconstruct F:=by
    funext θ
    obtain ⟨a,rfl⟩:=QuotientAddGroup.mk_surjective θ
    have hp:profile f a=profile F a:=congrFun hcircle (a:Real.Angle)
    have hv:=congrArg (fun x:ℝ=>(x:ℂ)) hp
    rw [profile_complex hfs hfR,profile_complex hFs hFR] at hv
    exact add_left_cancel hv
  have hfF:f=F:=by
    funext m
    have hv:=congrArg (fun v:Real.Angle→ℂ=>fourierCoeff v m) hValue
    rw [fourierCoeff_reconstruct hfs,fourierCoeff_reconstruct hFs] at hv
    exact hv
  have hArea:areaCoefficients hρ g=areaCoefficients hσ h:=by
    rw [areaCoefficients_eq,areaCoefficients_eq]
    exact congrArg AreaLinearCommutator.area hfF
  funext m
  have hG:=congrArg (fun v:E=>coefficients (weight ρ 1) v m) (WienerAreaChart.high_area hρ g hg hgl)
  have hH:=congrArg (fun v:E=>coefficients (weight σ 1) v m) (WienerAreaChart.high_area hσ h hh hhl)
  rw [coefficients_high] at hG hH
  change (if 2≤|(m:ℝ)| then areaCoefficients hρ g m else 0)=coefficients (weight ρ 1) g m at hG
  change (if 2≤|(m:ℝ)| then areaCoefficients hσ h m else 0)=coefficients (weight σ 1) h m at hH
  rw [hArea] at hG
  exact hG.symm.trans hH

theorem eq_of_density_ae {ρ:ℝ} (hρ:0≤ρ) (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hEq:RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))=ᵐ[volume]
      RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h))):g=h :=
  WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    (physical_coefficients_eq_of_density_ae hρ hρ g h hg hh hgl hhl hgr hhr hEq)

theorem integrable_translated_density {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (g:E) (b:Plane):
    Integrable (TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))) volume := by
  have hC:Continuous (Function.uncurry (fun _:Unit=>
      WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous.comp continuous_snd
  exact memLp_one_iff_integrable.mp (TranslatedRadialDensityPath.memLp (A:=Unit) (c:=fun _=>b) hη hC () 1)

theorem physical_coefficients_eq_of_translated_density_ae {ρ σ η:ℝ} (hρ:0≤ρ) (hσ:0≤σ)
    (hη:0<η) (b:Plane) (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hEq:TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))=ᵐ[volume]
      TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hσ (WienerAreaChart.coordinate hσ h))):
    coefficients (weight ρ 1) g=coefficients (weight σ 1) h := by
  have hAffine:Measure.QuasiMeasurePreserving (fun y:Plane=>b+η • y) volume volume:=
    (measurePreserving_add_left (volume:Measure Plane) b).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul (volume:Measure Plane) hη.ne')
  have hCore:RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))=ᵐ[volume]
      RadialAreaCentroid.density
      (WienerRadialChart.radius hσ (WienerAreaChart.coordinate hσ h)):=by
    filter_upwards [hAffine.ae_eq_comp hEq] with y hy
    change TranslatedRadialDensityPath.density η b _ (b+η • y)=
      TranslatedRadialDensityPath.density η b _ (b+η • y) at hy
    simp only [TranslatedRadialDensityPath.density_eq,add_sub_cancel_left,
      inv_smul_smul₀ hη.ne'] at hy
    exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hη.ne')) hy
  exact physical_coefficients_eq_of_density_ae hρ hσ g h hg hh hgl hhl hgr hhr hCore

theorem eq_of_translated_density_ae {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (b:Plane)
    (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64) (hgl:low g=0) (hhl:low h=0)
    (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hEq:TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))=ᵐ[volume]
      TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h))):g=h :=
  WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    (physical_coefficients_eq_of_translated_density_ae hρ hρ hη b g h hg hh hgl hhl hgr hhr hEq)

end EulerLean.Patch.WienerDensityInjectivity
