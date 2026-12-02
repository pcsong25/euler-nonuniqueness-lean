/-
Actual translated exterior observer errors, source PDF88/(3.19).
The same chart's genuine unit mass and integrable weighted rows justify
centering the ORIGINAL fields. Their actual translation jets preserve
both div and curl. The small graph factor in a field difference is kept.
Actual Fourier-strip reweighting then retains the SAME physical profiles
and bounds a graph difference by its genuine target weighted sum, even
above the stored model. No dynamics or observer estimate is an input.
-/
import EulerLean.Patch.RadialExteriorAveragingError
import EulerLean.Patch.RadialExteriorCentering
import EulerLean.Patch.WienerChartRadiusCompatibility

noncomputable section
namespace EulerLean.Patch.WeightedRadialObserverDifference
open Set Filter MeasureTheory Metric Euler CircularMultiplier WeightedWienerSpace
open WienerProjections FourierRadialConstraints RadialExteriorOperator
open RadialExteriorAveragingError RadialExteriorCentering WienerRadiusRestriction WienerChartRadiusCompatibility
local notation "E"=>Space ℤ

theorem error_centered {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4)
    (hmass:(∫y:Plane,RadialAreaCentroid.density (profile f) y)=1):
    error η (centered V b) 0 f=error η V b f:=by
  have hI:=(scaled_error hf hs hV hball hη hηR).1
  have hC:=(RadialAreaCentroid.integrable_density (continuous_profile f)).smul_const (V b)
  simp only [error,centered,zero_add,add_zero,sub_self,smul_sub]
  rw [integral_sub hI hC,integral_smul_const,hmass,one_smul,sub_zero]

theorem translated_field_difference {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64)
    (hgl:low g=0) (hgr:WienerReality.reality g=g)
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
      error η W c (WienerAreaChartGeometry.radialCoefficients hρ g)‖≤96*A*η^2/R*‖g‖:=by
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
  have hb:=chart_field_difference hρ g hg hgl hgr hO hVC hWC hdivVC hcurlVC hdivWC hcurlWC
    hR hball hAD hη hηR
  have hc:=WienerAreaChart.coordinate_spec hρ g hg
  have hf:Summable (fun m=>‖WienerAreaChartGeometry.radialCoefficients hρ g m‖):=
    WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hs:(∑'m,‖WienerAreaChartGeometry.radialCoefficients hρ g m‖)<1:=
    WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g) (by linarith only [hc.1,hg])
  have hm:=(WienerAreaChartGeometry.unit_mass hρ g hg hgl hgr).2
  rw [error_centered hf hs hV.continuousOn hballV hη hηR hm,
    error_centered hf hs hW.continuousOn hballW hη hηR hm] at hb
  exact hb

theorem weighted_difference {ρ β σ:ℝ} (hρ:0≤ρ) (hβ:0≤β) (hrs:ρ≤σ)
    (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hDiffSum:Summable (fun m=>weight β 1 m*‖coefficients (weight ρ 1) (g-h) m‖))
    (hHSum:Summable (fun m=>weight σ 1 m*‖coefficients (weight ρ 1) h m‖))
    {S T:Set Plane} (hS:IsOpen S) (hT:IsOpen T) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W T)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈T,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈T,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R A Δ η:ℝ} (hR:0<R) (hA0:0≤A) (hΔ0:0≤Δ)
    (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆T)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A)
    (hDelta:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤Δ)
    (hη:0<η) (hηR:η≤R/4):
    ‖error η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      error η W c (WienerAreaChartGeometry.radialCoefficients hρ h)‖≤
      96*η^2/R*(A*wienerNorm β 1 (coefficients (weight ρ 1) (g-h))+
        Δ*wienerNorm σ 1 (coefficients (weight ρ 1) h)):=by
  let α:=min ρ β
  have hα:0≤α:=le_min hρ hβ
  have har:α≤ρ:=min_le_left _ _
  have hab:α≤β:=min_le_right _ _
  let G:E:=radiusOperator har 1 g
  let H:E:=radiusOperator har 1 h
  have hG:‖G‖≤1/64:=(norm_radius_le har g).trans hg
  have hH:‖H‖≤1/64:=(norm_radius_le har h).trans hh
  have hDG:coefficients (weight α 1) (G-H)=coefficients (weight ρ 1) (g-h):=by
    rw [show G-H=radiusOperator har 1 (g-h) from (map_sub _ _ _).symm,physical_coefficients_radiusOperator]
  have hDH:coefficients (weight α 1) H=coefficients (weight ρ 1) h:=physical_coefficients_radiusOperator har 1 h
  have hNormDiff:‖G-H‖≤wienerNorm β 1 (coefficients (weight ρ 1) (g-h)):=by
    rw [norm_eq_wienerNorm,hDG]
    have hl:Summable (fun m=>weight α 1 m*‖coefficients (weight ρ 1) (g-h) m‖):=by
      rw [←hDG];exact summable_coefficients (weight_pos α 1) (G-H)
    exact hl.tsum_le_tsum (fun m=>mul_le_mul_of_nonneg_right (weight_mono hab 1 m) (norm_nonneg _)) hDiffSum
  have hNormH:‖H‖≤wienerNorm σ 1 (coefficients (weight ρ 1) h):=by
    rw [norm_eq_wienerNorm,hDH]
    have hl:Summable (fun m=>weight α 1 m*‖coefficients (weight ρ 1) h m‖):=by
      rw [←hDH];exact summable_coefficients (weight_pos α 1) H
    exact hl.tsum_le_tsum (fun m=>mul_le_mul_of_nonneg_right (weight_mono (har.trans hrs) 1 m) (norm_nonneg _)) hHSum
  have hFg:=physical_radial_coefficients hα hρ har g hg
  have hFh:=physical_radial_coefficients hα hρ har h hh
  have hGraph:=chart_graph_difference hα G H hG hH (preserves_high har g hgl) (preserves_high har h hhl)
    (preserves_reality har g hgr) (preserves_reality har h hhr) hS hV hdivV hcurlV hR hballV hA hη hηR
  have hField:=translated_field_difference hα H hH (preserves_high har h hhl) (preserves_reality har h hhr)
    hS hT hV hW hdivV hcurlV hdivW hcurlW hR hballV hballW hDelta hη hηR
  rw [hFg,hFh] at hGraph
  rw [hFh] at hField
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hGraph hField).trans (by
    have hOne:=mul_le_mul_of_nonneg_left hNormDiff (by positivity : 0≤96*A*η^2/R)
    have hTwo:=mul_le_mul_of_nonneg_left hNormH (by positivity : 0≤96*Δ*η^2/R)
    exact (add_le_add hOne hTwo).trans_eq (by ring)))

end EulerLean.Patch.WeightedRadialObserverDifference
