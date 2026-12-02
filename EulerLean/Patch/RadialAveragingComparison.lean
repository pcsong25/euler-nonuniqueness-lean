/-
Actual centered exterior averaging comparison, source (3.19)/PDF88.
The literal constant is cancelled only after BOTH weighted rows are L1
and actual chart unit mass is derived. True translation derivatives then
identify the two original centroid balls with a common neighborhood.

For the SAME real/high charts at different original centers b and c,
the actual probability-domain averaging errors satisfy
96*eta^2/R*(A*||g-h||_1+DeltaA*||h||_1).
Thus the field-change term retains the SMALL GRAPH FACTOR and vanishes
for a disk. DeltaA is the instantaneous translated gradient difference;
no derivative of it, prescribed centroid orbit, assigned average or
dynamic graph comparison is used. Physical transported-tag substitution
and the source-uniform evolution estimates remain separate.
-/
import EulerLean.Patch.RadialExteriorAveragingError

noncomputable section
namespace EulerLean.Patch.RadialAveragingComparison
open Set Filter MeasureTheory Metric Euler CircularMultiplier WeightedWienerSpace
open WienerProjections FourierReconstruction FourierRadialConstraints RadialMonomialMean
open RadialExteriorOperator RadialExteriorCentering RadialExteriorAveragingError

theorem error_centered {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4)
    (hmass:(∫y:Plane,RadialAreaCentroid.density (profile f) y)=1):
    error η (centered V b) 0 f=error η V b f := by
  have hI:=(scaled_error hf hs hV hball hη hηR).1
  have hμ:=RadialAreaCentroid.integrable_density (continuous_profile f)
  have hC:=hμ.smul_const (V b)
  simp only [error,centered,zero_add,add_zero,sub_self,sub_zero,smul_sub]
  rw [integral_sub hI hC,integral_smul_const,hmass,one_smul]

theorem translated_field_difference {ρ:ℝ} (hρ:0≤ρ)
    (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
    {S T:Set Plane} (hS:IsOpen S) (hT:IsOpen T) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W T)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈T,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈T,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R A η:ℝ} (hR:0<R) (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆T)
    (hA:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤A)
    (hη:0<η) (hηR:η≤R/4):
    ‖error η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      error η W c (WienerAreaChartGeometry.radialCoefficients hρ g)‖≤96*A*η^2/R*‖g‖ := by
  let O:Set Plane:=(fun z:Plane=>b+z) ⁻¹' S ∩ (fun z:Plane=>c+z) ⁻¹' T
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
  have hb:=chart_field_difference hρ g hg hgl hgr hO hVC hWC hdivVC hcurlVC hdivWC hcurlWC
    hR hball hAD hη hηR
  have hc:=WienerAreaChart.coordinate_spec hρ g hg
  have hf:Summable (fun m=>‖WienerAreaChartGeometry.radialCoefficients hρ g m‖):=
    WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hs:(∑'m,‖WienerAreaChartGeometry.radialCoefficients hρ g m‖)<1:=
    WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g)
      (by linarith only [hc.1,hg])
  have hm:=(WienerAreaChartGeometry.unit_mass hρ g hg hgl hgr).2
  rw [error_centered hf hs hV.continuousOn hballV hη hηR hm,
    error_centered hf hs hW.continuousOn hballW hη hηR hm] at hb
  exact hb

theorem joint_error_difference {ρ:ℝ} (hρ:0≤ρ)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    {S T:Set Plane} (hS:IsOpen S) (hT:IsOpen T) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W T)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈T,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈T,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R A D η:ℝ} (hR:0<R) (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆T)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A)
    (hD:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤D)
    (hη:0<η) (hηR:η≤R/4):
    ‖error η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      error η W c (WienerAreaChartGeometry.radialCoefficients hρ h)‖≤
      96*η^2/R*(A*‖g-h‖+D*‖h‖) := by
  have hGraph:=chart_graph_difference hρ g h hg hh hgl hhl hgr hhr hS hV hdivV hcurlV hR hballV hA hη hηR
  have hField:=translated_field_difference hρ h hh hhl hhr hS hT hV hW hdivV hcurlV hdivW hcurlW
    hR hballV hballW hD hη hηR
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (error η V b (WienerAreaChartGeometry.radialCoefficients hρ h)) _).trans
    ((add_le_add hGraph hField).trans_eq (by ring))

end EulerLean.Patch.RadialAveragingComparison
