/-
Actual physical averaging for radial probability charts, source (3.19).
Only LOCAL continuity of the exterior is needed. Genuine physical/core
weighted integrability follows from the literal top-height, compact
carriers and actual affine maps before Lebesgue translation and the
true two-dimensional Haar scaling cancel the density Jacobian.

The original physical averaging error is exactly the proved core error.
AE equality with that SAME chart therefore transfers both integrability
and the original raw integral. The final actual-density comparison
retains eta^2*(A*||g-h||_1+DeltaA*||h||_1), including the small graph
factor on the field change. No average, global exterior regularity,
centroid trajectory, transport or dynamic graph estimate is assumed.
-/
import EulerLean.Patch.RadialAveragingComparison
import EulerLean.Patch.WienerPhysicalCentroid

noncomputable section
namespace EulerLean.Patch.RadialPhysicalAveraging
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace WienerAreaChart
open RadialExteriorAveragingError FourierRadialConstraints

theorem weighted_affine_local {η:ℝ} (hη:0<η) {R:ℝ→ℝ} (hR:Continuous R)
    (hB:∀θ,R θ≤2) (b:Plane) {S:Set Plane} {F:Plane→Plane} (hF:ContinuousOn F S)
    (hball:closedBall b (2*η)⊆S):
    Integrable (fun x:Plane=>TranslatedRadialDensityPath.density η b R x • F x) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • F (b+η • y)) volume ∧
    (∫x:Plane,TranslatedRadialDensityPath.density η b R x • F x)=
      ∫y:Plane,RadialAreaCentroid.density R y • F (b+η • y) := by
  have hTop:=RadialExteriorOperator.memLp_density hR ⊤
  have hMP:MeasurePreserving (fun x:Plane=>x-b) volume volume:=by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-b)
  have hPhysTop:MemLp (TranslatedRadialDensityPath.density η b R) ⊤ volume:=
    (SpatialLpScaling.memLp_density (inv_pos.mpr hη) 1 hTop).comp_measurePreserving hMP
  have hI:=CenteredDensityEstimate.integrable_weighted hPhysTop
    (Eventually.of_forall (fun x hx=>WienerPhysicalCentroid.physical_carrier hη hB b x (by simpa only [mul_comm] using hx)))
    (hF.mono hball)
  have hAff:Continuous (fun y:Plane=>b+η • y):=continuous_const.add (continuous_id.const_smul η)
  have hMap:MapsTo (fun y:Plane=>b+η • y) (closedBall (0:Plane) 2) S:=by
    intro y hy
    apply hball
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
    rw [mem_closedBall,dist_zero_right] at hy
    nlinarith only [hy,hη]
  have hJ:=CenteredDensityEstimate.integrable_weighted hTop
    (Eventually.of_forall (fun y hy=>RadialPatchMeanContinuity.density_zero_outside hB hy))
    (hF.comp hAff.continuousOn hMap)
  refine ⟨hI,hJ,?_⟩
  let H:Plane→Plane:=fun y=>RadialAreaCentroid.density R y • F (b+η • y)
  have hs:(∫z:Plane,RadialAreaCentroid.density R (η⁻¹ • z) • F (b+z))=
      (η⁻¹^2)⁻¹ • ∫y:Plane,H y:=by
    have hh:=(volume:Measure Plane).integral_comp_smul_of_nonneg H η⁻¹ (hR:=(inv_pos.mpr hη).le)
    simpa only [Complex.finrank_real_complex,H,smul_smul,mul_inv_cancel₀ hη.ne',one_smul] using hh
  calc
    _ = ∫z:Plane,TranslatedRadialDensityPath.density η b R (b+z) • F (b+z):=
      (integral_add_left_eq_self _ b).symm
    _ = ∫z:Plane,(η⁻¹^2) • (RadialAreaCentroid.density R (η⁻¹ • z) • F (b+z)):=by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z=>by
        simp only [TranslatedRadialDensityPath.density_eq,add_sub_cancel_left,mul_smul])
    _ = (η⁻¹^2) • ((η⁻¹^2)⁻¹ • ∫y:Plane,H y):=by rw [integral_smul,hs]
    _ = _:=by rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 (inv_ne_zero hη.ne')),one_smul]

theorem chart_observer_identity {ρ η L:ℝ} (hρ:0≤ρ) (hη:0<η) (g:Space ℤ) (hg:‖g‖≤1/64)
    {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S) {b:Plane}
    (hball:closedBall b L⊆S) (hηL:η≤L/4):
    let R:=WienerRadialChart.radius hρ (coordinate hρ g)
    Integrable (fun x:Plane=>TranslatedRadialDensityPath.density η b R x • V x) volume ∧
    (∫x:Plane,TranslatedRadialDensityPath.density η b R x • V x)-V b=
      error η V b (WienerAreaChartGeometry.radialCoefficients hρ g) := by
  dsimp only
  have hR:Continuous (WienerRadialChart.radius hρ (coordinate hρ g)):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hB (θ:ℝ):WienerRadialChart.radius hρ (coordinate hρ g) θ≤2:=
    (WienerRadiusGeometry.radius_bounds hρ g hg θ).2
  have hb:closedBall b (2*η)⊆S:=
    (closedBall_subset_closedBall (by linarith only [hηL,hη]:2*η≤L)).trans hball
  have hh:=weighted_affine_local hη hR hB b hV hb
  exact ⟨hh.1,congrArg (fun z:Plane=>z-V b) hh.2.2⟩

theorem observer_of_ae_chart {ρ η L:ℝ} (hρ:0≤ρ) (hη:0<η) (g:Space ℤ) (hg:‖g‖≤1/64)
    {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S) {b:Plane}
    (hball:closedBall b L⊆S) (hηL:η≤L/4) {μ:Plane→ℝ}
    (hμ:μ=ᵐ[volume] TranslatedRadialDensityPath.density η b (WienerRadialChart.radius hρ (coordinate hρ g))):
    Integrable (fun x:Plane=>μ x • V x) volume ∧
    (∫x:Plane,μ x • V x)-V b=error η V b (WienerAreaChartGeometry.radialCoefficients hρ g) := by
  have hh:=chart_observer_identity hρ hη g hg hV hball hηL
  have he:(fun x:Plane=>μ x • V x)=ᵐ[volume]
      (fun x:Plane=>TranslatedRadialDensityPath.density η b (WienerRadialChart.radius hρ (coordinate hρ g)) x • V x):=by
    filter_upwards [hμ] with x hx
    rw [hx]
  exact ⟨hh.1.congr he.symm,(congrArg (fun z:Plane=>z-V b) (integral_congr_ae he)).trans hh.2⟩


theorem comparison_of_ae_charts {ρ:ℝ} (hρ:0≤ρ)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:WienerProjections.low g=0) (hhl:WienerProjections.low h=0)
    (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    {S T:Set Plane} (hS:IsOpen S) (hT:IsOpen T) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W T)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈T,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈T,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R A D η:ℝ} (hR:0<R) (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆T)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A)
    (hD:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤D)
    (hη:0<η) (hηR:η≤R/4) {μ ν:Plane→ℝ}
    (hμ:μ=ᵐ[volume] TranslatedRadialDensityPath.density η b (WienerRadialChart.radius hρ (coordinate hρ g)))
    (hν:ν=ᵐ[volume] TranslatedRadialDensityPath.density η c (WienerRadialChart.radius hρ (coordinate hρ h))):
    Integrable (fun x:Plane=>μ x • V x) volume ∧ Integrable (fun x:Plane=>ν x • W x) volume ∧
    ‖((∫x:Plane,μ x • V x)-V b)-((∫x:Plane,ν x • W x)-W c)‖≤
      96*η^2/R*(A*‖g-h‖+D*‖h‖) := by
  have hI:=observer_of_ae_chart hρ hη g hg hV.continuousOn hballV hηR hμ
  have hJ:=observer_of_ae_chart hρ hη h hh hW.continuousOn hballW hηR hν
  refine ⟨hI.1,hJ.1,?_⟩
  rw [hI.2,hJ.2]
  exact RadialAveragingComparison.joint_error_difference hρ g h hg hh hgl hhl hgr hhr
    hS hT hV hW hdivV hcurlV hdivW hcurlW hR hballV hballW hA hD hη hηR

end EulerLean.Patch.RadialPhysicalAveraging
