/-
The actual area chart gives the SAME real physical radial patch, PDF84.
Reflection equivariance is derived from uniqueness of the original radial
chart's proved fixed point, then from the new area fixed-point uniqueness.
Actual physical coefficients satisfy H=r+r*r/2 and H0=0. For real high
input g with norm<=1/64, the SAME positive periodic C1 radial profile has
genuine unit mass and zero first moment, with both tested integrabilities.
No physical constraint, reality property, inverse law, higher-order input,
analytic chart dependence or contour evolution is assumed as an oracle.
-/
import EulerLean.Patch.WienerAreaChart
import EulerLean.Patch.AreaLinearCommutator

noncomputable section
namespace EulerLean.Patch.WienerAreaChartGeometry
open Set MeasureTheory WeightedWienerSpace WienerProjections WienerLowChart WienerLowChartStability
open WienerReality WienerAreaChart CircularMultiplier
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0 ≤ ρ)

theorem radial_chart_reflection (v : E) (hv : ‖v‖ ≤ 1/16) :
    reality (chart hρ 1 v)=chart hρ 1 (reality v) := by
  have hrv : ‖reality v‖ ≤ 1/16 := by simpa only [norm_reality] using hv
  have hc := chart_spec hρ 1 v hv
  have hn : ‖reality (chart hρ 1 v)‖ ≤ 2*‖reality v‖^2 := by simpa only [norm_reality] using hc.1
  apply (chart_spec hρ 1 (reality v) hrv).2.2.2 _ hn
  rw [← WienerReality.reality_phi hρ 1 v (chart hρ 1 v),hc.2.2.1]

theorem shape_reflection (v : E) (hv : ‖v‖ ≤ 1/16) :
    reality (shape hρ v)=shape hρ (reality v) := by
  simp only [shape,reality_add,radial_chart_reflection hρ v hv]

theorem phi_reflection (g v : E) (hv : ‖v‖ ≤ 1/16) :
    reality (WienerAreaChart.phi hρ g v)=WienerAreaChart.phi hρ (reality g) (reality v) := by
  simp only [WienerAreaChart.phi,reality_sub,reality_smul,reality_high,reality_square,shape_reflection hρ v hv]
  norm_num

theorem coordinate_real (g : E) (hg : ‖g‖ ≤ 1/64) (hr : reality g=g) :
    reality (coordinate hρ g)=coordinate hρ g := by
  have hc := coordinate_spec hρ g hg
  have hv : ‖coordinate hρ g‖ ≤ 1/16 := by linarith only [hc.1,hg]
  have hn : ‖reality (coordinate hρ g)‖ ≤ 2*‖g‖ := by simpa only [norm_reality] using hc.1
  apply hc.2.2 _ hn
  calc
    _ = WienerAreaChart.phi hρ (reality g) (reality (coordinate hρ g)) := by rw [hr]
    _ = reality (WienerAreaChart.phi hρ g (coordinate hρ g)) := (phi_reflection hρ g _ hv).symm
    _ = _ := by rw [hc.2.1]

def radialCoefficients (g : E) : ℤ → ℂ :=
  WienerRadialChart.shapeCoefficients hρ (coordinate hρ g)

def areaCoefficients (g : E) : ℤ → ℂ :=
  coefficients (weight ρ 1) (area hρ (coordinate hρ g))

theorem coefficients_area (v : E) :
    coefficients (weight ρ 1) (area hρ v)=
      AreaLinearCommutator.area (WienerRadialChart.shapeCoefficients hρ v) := by
  simp only [area,WeightedWienerAlgebra.coefficients_add,WeightedWienerAlgebra.coefficients_smul,
    square,coefficients_productOperator,AreaLinearCommutator.area]
  rfl

theorem areaCoefficients_eq (g : E) :
    areaCoefficients hρ g=AreaLinearCommutator.area (radialCoefficients hρ g) :=
  coefficients_area hρ _

theorem area_zero (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    areaCoefficients hρ g 0=0 := by
  have hc := coordinate_spec hρ g hg
  have hv : ‖coordinate hρ g‖ ≤ 1/16 := by linarith only [hc.1,hg]
  have h0 := (chart_source_constraints hρ 1 (coordinate hρ g) hv (coordinate_low hρ g hg hhigh)).2.1
  rw [areaCoefficients_eq]
  change radialCoefficients hρ g 0+(1/2:ℂ)*WienerConvolution.convolution (radialCoefficients hρ g) (radialCoefficients hρ g) 0=0
  change radialCoefficients hρ g 0=(-1/2:ℂ)*WienerConvolution.convolution (radialCoefficients hρ g) (radialCoefficients hρ g) 0 at h0
  rw [h0]
  ring

theorem radial_reality (g : E) (hg : ‖g‖ ≤ 1/64) (hr : reality g=g) (m : ℤ) :
    radialCoefficients hρ g (-m)=star (radialCoefficients hρ g m) := by
  have hc := coordinate_spec hρ g hg
  exact WienerRadialChart.coefficients_real hρ _ (by linarith only [hc.1,hg]) (coordinate_real hρ g hg hr) m

theorem radius_positive (g : E) (hg : ‖g‖ ≤ 1/64) :
    ∀ θ, 0<WienerRadialChart.radius hρ (coordinate hρ g) θ := by
  have hc := coordinate_spec hρ g hg
  exact WienerRadialChart.radius_positive hρ _ (by linarith only [hc.1,hg])

theorem unit_mass (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) (hr : reality g=g) :
    Integrable (RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ g))) volume ∧
      (∫ y:Plane, RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ g)) y)=1 := by
  have hc := coordinate_spec hρ g hg
  exact WienerRadialChart.unit_mass hρ _ (by linarith only [hc.1,hg])
    (coordinate_low hρ g hg hhigh) (coordinate_real hρ g hg hr)

theorem centered (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) (hr : reality g=g) :
    Integrable (fun y:Plane => RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ g)) y • y) volume ∧
      (∫ y:Plane, RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ g)) y • y)=0 := by
  have hc := coordinate_spec hρ g hg
  exact WienerRadialChart.centered hρ _ (by linarith only [hc.1,hg])
    (coordinate_low hρ g hg hhigh) (coordinate_real hρ g hg hr)


theorem area_coefficients_decomposition (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    areaCoefficients hρ g=coefficients (weight ρ 1) g+
      coefficients (weight ρ 1) (correction hρ g) := by
  rw [areaCoefficients,area_eq_input_add_correction hρ g hg hhigh,
    WeightedWienerAlgebra.coefficients_add]

theorem contDiff_one_radius (g : E) :
    ContDiff ℝ 1 (WienerRadialChart.radius hρ (coordinate hρ g)) :=
  WienerRadialChart.contDiff_one_radius hρ _

theorem periodic_radius (g : E) :
    Function.Periodic (WienerRadialChart.radius hρ (coordinate hρ g)) (2*Real.pi) :=
  WienerRadialChart.periodic_radius hρ _

end EulerLean.Patch.WienerAreaChartGeometry
