import EulerLean.Patch.RadialPatchDifference

/-!
# Actual affine cancellation for two centered probability patch charts

Source PDF88, the constant/linear cancellations preceding (3.18).
The SAME proved real high-mode chart supplies genuine unit mass and zero
centered first moment for EACH profile. Weighted constant, linear and
remainder integrabilities are established before subtracting integrals or
commuting a bounded real linear map with the first-moment integral.

Only global AE strong measurability of the tested field is required.
Its remainder bound is needed solely on the actual closed ball of radius2;
thus a kernel pole elsewhere need not be hidden behind a false global
continuity hypothesis. Genuine compact weighted remainder integrability
then supplies the original field's integrability as well. The final
comparison combines actual affine cancellation with the proved absolute
density-difference estimate, retaining the linear chart difference factor.

The explicit remainder bound is an honest generic static calculus input,
to be derived for the actual off-patch kernel jets in the next leaf. It is
not an assumed velocity-difference/PDE law. No dynamic proportional graph
difference, time derivative, source-uniform lifetime or full Lemma3.4 is
claimed. No frozen/private proof is modified or postulated.
-/

noncomputable section
namespace EulerLean.Patch.RadialAffineCancellation
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology
local notation "E" => Space ℤ

theorem integral_remainder {ρ U : ℝ} (hρ : 0 ≤ ρ) (g : E)
    (hg : ‖g‖ ≤ 1/64) (hHigh : WienerProjections.low g=0) (hReal : WienerReality.reality g=g)
    {F : Plane → Plane} (hF : AEStronglyMeasurable F volume)
    (z : Plane) (L : Plane →L[ℝ] Plane)
    (hBound : ∀ y ∈ Metric.closedBall (0 : Plane) 2, ‖F y-z-L y‖ ≤ U) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • F y) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • (F y-z-L y)) volume ∧
    (∫ y : Plane, RadialAreaCentroid.density R y • F y)-z =
      ∫ y : Plane, RadialAreaCentroid.density R y • (F y-z-L y) := by
  let R := WienerRadialChart.radius hρ (coordinate hρ g)
  let q : Plane → Plane := fun y => F y-z-L y
  have hMass := WienerAreaChartGeometry.unit_mass hρ g hg hHigh hReal
  have hCenter := WienerAreaChartGeometry.centered hρ g hg hHigh hReal
  have hR : Continuous R := (WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hRB (θ : ℝ) : R θ ≤ 2 := (WienerRadiusGeometry.radius_bounds hρ g hg θ).2
  have hq : AEStronglyMeasurable q volume :=
    (hF.sub aestronglyMeasurable_const).sub L.continuous.aestronglyMeasurable
  have hqI : Integrable (fun y : Plane => RadialAreaCentroid.density R y • q y) volume :=
    RadialPatchDifference.integrable_weighted_of_bound hR hRB hq hBound
  have hZI : Integrable (fun y : Plane => RadialAreaCentroid.density R y • z) volume := hMass.1.smul_const z
  have hLI : Integrable (fun y : Plane => RadialAreaCentroid.density R y • L y) volume := by
    simpa only [map_smul] using L.integrable_comp hCenter.1
  have hLzero : (∫ y : Plane, RadialAreaCentroid.density R y • L y)=0 := by
    calc
      _ = L (∫ y : Plane, RadialAreaCentroid.density R y • y) := by
        simpa only [map_smul] using L.integral_comp_comm hCenter.1
      _ = 0 := by rw [hCenter.2,map_zero]
  have heq : (fun y : Plane => RadialAreaCentroid.density R y • F y) =
      fun y => RadialAreaCentroid.density R y • q y+
        RadialAreaCentroid.density R y • z+RadialAreaCentroid.density R y • L y := by
    funext y
    simp only [q,smul_sub]
    abel
  have hFI : Integrable (fun y : Plane => RadialAreaCentroid.density R y • F y) volume := by
    rw [heq]
    exact (hqI.add hZI).add hLI
  refine ⟨hFI,hqI,?_⟩
  have ha := integral_add (hqI.add hZI) hLI
  have hb := integral_add hqI hZI
  simp only [Pi.add_apply] at ha hb
  have hm : (∫ y : Plane, RadialAreaCentroid.density R y)=1 := hMass.2
  rw [heq,ha,hb,integral_smul_const,hm,one_smul,hLzero,add_zero,add_sub_cancel_right]

theorem difference_bound {ρ U : ℝ} (hρ : 0 ≤ ρ) (g h : E)
    (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h)
    {F : Plane → Plane} (hF : AEStronglyMeasurable F volume)
    (z : Plane) (L : Plane →L[ℝ] Plane) (hU : 0 ≤ U)
    (hBound : ∀ y ∈ Metric.closedBall (0 : Plane) 2, ‖F y-z-L y‖ ≤ U) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • F y) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density S y • F y) volume ∧
    ‖(∫ y : Plane, RadialAreaCentroid.density R y • F y)-
      ∫ y : Plane, RadialAreaCentroid.density S y • F y‖ ≤ 12*U*‖g-h‖ := by
  have hG := integral_remainder hρ g hg hgHigh hgReal hF z L hBound
  have hH := integral_remainder hρ h hh hhHigh hhReal hF z L hBound
  have hq : AEStronglyMeasurable (fun y : Plane => F y-z-L y) volume :=
    (hF.sub aestronglyMeasurable_const).sub L.continuous.aestronglyMeasurable
  have hb := RadialPatchDifference.chart_weighted_difference hρ g h hg hh hU hq hBound
  refine ⟨hG.1,hH.1,?_⟩
  have heq : (∫ y : Plane, RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ g)) y • F y)-
      ∫ y : Plane, RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ h)) y • F y =
      ((∫ y : Plane, RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ g)) y • F y)-z)-
      ((∫ y : Plane, RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ h)) y • F y)-z) := by abel
  rw [heq,hG.2.2,hH.2.2]
  exact hb.2.2

end EulerLean.Patch.RadialAffineCancellation
