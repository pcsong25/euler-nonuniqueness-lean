/-
Literal centroid-coordinate exterior fields, source PDF27/85--88.
The actual field is V(b+z)-V(b). Genuine weighted integrability and actual
unit mass precede cancellation of its constant term in the patch mean.
The FULL physical normal operator is unchanged by this centering.
Actual translation derivatives preserve divergence and curl without any
time derivative of the center or moving-frame smoothness assumption.

For the SAME actual area-chart graph, two DIFFERENT original centers
therefore satisfy the full Fourier field-difference bound in terms of
||DV(b+z)-DW(c+z)|| on the common translated circle. Unit mass is derived
from the actual real/high chart in this application. No supplied centered
field identity, averaging estimate, centroid orbit or PDE is assumed.
-/
import EulerLean.Patch.RadialExteriorFieldDifference

noncomputable section
namespace EulerLean.Patch.RadialExteriorCentering
open Set Filter MeasureTheory Metric Euler CircularMultiplier WeightedWienerSpace
open WienerProjections FourierReconstruction RadialExteriorOperator FourierRadialConstraints RadialSeriesMean
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

def centered (V:Plane→Plane) (b:Plane) (z:Plane):Plane:=V (b+z)-V b

theorem mean_centered {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4)
    (hmass:(∫y:Plane,RadialAreaCentroid.density (profile f) y)=1):
    mean η (centered V b) 0 f=mean η V b f-η • V b := by
  have hI:=RadialExteriorFieldDifference.integrable_mean_local hf hs hV hball hη hηR
  have hμ:=RadialAreaCentroid.integrable_density (continuous_profile f)
  have hC:=hμ.smul_const (η • V b)
  simp only [mean,centered,zero_add,smul_sub]
  rw [integral_sub hI hC,integral_smul_const,hmass,one_smul]

theorem areaNormal_centered {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4)
    (hmass:(∫y:Plane,RadialAreaCentroid.density (profile f) y)=1) (θ:𝕋):
    areaNormal η (centered V b) 0 f θ=areaNormal η V b f θ := by
  have hD:deRotated η (centered V b) 0 f θ=deRotated η V b f θ:=by
    simp only [deRotated,mean_centered hf hs hV hball hη hηR hmass,centered,boundary,zero_add,smul_sub]
    congr 1
    abel
  simp only [areaNormal,hD]

theorem hasFDerivAt_centered {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) {b z:Plane} (hz:b+z∈S):
    HasFDerivAt (centered V b) (fderiv ℝ V (b+z)) z := by
  have hT:HasFDerivAt (fun x:Plane=>b+x) (ContinuousLinearMap.id ℝ Plane) z:=
    (hasFDerivAt_id z).const_add b
  have hh:=(((hV (b+z) hz).differentiableAt (hS.mem_nhds hz)).hasFDerivAt.comp z hT).sub_const (V b)
  simpa only [centered,ContinuousLinearMap.comp_id] using! hh

theorem translated_fourier_field_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S T:Set Plane} (hS:IsOpen S) (hT:IsOpen T) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W T)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈T,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈T,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R A η:ℝ} (hR:0<R) (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆T)
    (hA:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤A)
    (hη:0<η) (hηR:η≤R/4):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    let D:=fourierCoeff (fun θ:𝕋=>(areaNormal η V b f θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(areaNormal η W c f θ:ℂ))
    Summable (fun m=>weight ρ 1 m*‖D m‖) ∧
    wienerNorm ρ 1 D≤2000*A*η^2*(1+wienerNorm ρ 2 (coefficients (weight ρ 1) g)) := by
  dsimp only
  let O: Set Plane:=(fun z:Plane=>b+z) ⁻¹' S ∩ (fun z:Plane=>c+z) ⁻¹' T
  have hO:IsOpen O:=(hS.preimage (continuous_const.add continuous_id)).inter
    (hT.preimage (continuous_const.add continuous_id))
  have hball:closedBall (0:Plane) R⊆O:=by
    intro z hz
    exact ⟨hballV (by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz),
      hballW (by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz)⟩
  have hDV (z:Plane) (hz:z∈O):HasFDerivAt (centered V b) (fderiv ℝ V (b+z)) z:=
    hasFDerivAt_centered hS hV hz.1
  have hDW (z:Plane) (hz:z∈O):HasFDerivAt (centered W c) (fderiv ℝ W (c+z)) z:=
    hasFDerivAt_centered hT hW hz.2
  have hVC:DifferentiableOn ℝ (centered V b) O:=fun z hz=>(hDV z hz).differentiableAt.differentiableWithinAt
  have hWC:DifferentiableOn ℝ (centered W c) O:=fun z hz=>(hDW z hz).differentiableAt.differentiableWithinAt
  have hdivVC:∀z∈O,PlanarDivCurl.divergenceMap (fderiv ℝ (centered V b) z)=0:=by
    intro z hz
    rw [(hDV z hz).fderiv]
    exact hdivV _ hz.1
  have hcurlVC:∀z∈O,PlanarConvection.curlMap (fderiv ℝ (centered V b) z)=0:=by
    intro z hz
    rw [(hDV z hz).fderiv]
    exact hcurlV _ hz.1
  have hdivWC:∀z∈O,PlanarDivCurl.divergenceMap (fderiv ℝ (centered W c) z)=0:=by
    intro z hz
    rw [(hDW z hz).fderiv]
    exact hdivW _ hz.2
  have hcurlWC:∀z∈O,PlanarConvection.curlMap (fderiv ℝ (centered W c) z)=0:=by
    intro z hz
    rw [(hDW z hz).fderiv]
    exact hcurlW _ hz.2
  have hAD:∀z∈sphere (0:Plane) R,‖fderiv ℝ (centered V b) z-fderiv ℝ (centered W c) z‖≤A:=by
    intro z hz
    have hzO:=hball (sphere_subset_closedBall hz)
    rw [(hDV z hzO).fderiv,(hDW z hzO).fderiv]
    exact hA z hz
  have hb:=RadialExteriorFieldDifference.actual_fourier_field_difference hρ0 hρ g hg hgl hgr hg2
    hO hVC hWC hdivVC hcurlVC hdivWC hcurlWC hR hball hAD hη hηR
  have hc:=WienerAreaChart.coordinate_spec hρ0 g hg
  have hf:Summable (fun m=>‖WienerAreaChartGeometry.radialCoefficients hρ0 g m‖):=
    WienerRadialChart.coefficient_summability hρ0 (WienerAreaChart.coordinate hρ0 g)
  have hs:(∑'m,‖WienerAreaChartGeometry.radialCoefficients hρ0 g m‖)<1:=
    WienerRadialChart.coefficient_sum_small hρ0 (WienerAreaChart.coordinate hρ0 g)
      (by linarith only [hc.1,hg])
  have hm:=(WienerAreaChartGeometry.unit_mass hρ0 g hg hgl hgr).2
  have heV:(fun θ:𝕋=>(areaNormal η (centered V b) 0
      (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))=
      (fun θ:𝕋=>(areaNormal η V b (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ)):=
    funext (fun θ=>congrArg Complex.ofReal (areaNormal_centered hf hs hV.continuousOn hballV hη hηR hm θ))
  have heW:(fun θ:𝕋=>(areaNormal η (centered W c) 0
      (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))=
      (fun θ:𝕋=>(areaNormal η W c (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ)):=
    funext (fun θ=>congrArg Complex.ofReal (areaNormal_centered hf hs hW.continuousOn hballW hη hηR hm θ))
  simpa only [heV,heW] using hb

end EulerLean.Patch.RadialExteriorCentering
