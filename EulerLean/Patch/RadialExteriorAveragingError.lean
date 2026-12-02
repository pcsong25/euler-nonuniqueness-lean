/-
Actual exterior averaging errors, source PDF85/88 and (3.19).
The literal pi^-1 DOMAIN integral is divided by neither a guessed mass
nor an assigned mean. Actual scaled and unscaled rows are integrable
before their true eta-normalization identity. The SAME real/high chart
has unit mass and zero first moment; its actual Taylor mean starts at
n=2. The genuine quadratic Cauchy tail supplies the extra spatial eta.

The same-field graph error is <=96*A*eta^2/R*||g-h||_1. The exact disk
error vanishes, so the actual fixed-graph field difference retains the
SMALL GRAPH FACTOR: <=96*DeltaA*eta^2/R*||g||_1. No graph W2 or DeltaA
 time derivative is assumed. No time-comparison or transported-tag
identification is claimed by these static estimates.
-/
import EulerLean.Patch.ExteriorQuadraticCoefficientTail

noncomputable section
namespace EulerLean.Patch.RadialExteriorAveragingError
open Set Filter MeasureTheory Metric Euler CircularMultiplier WeightedWienerSpace
open WienerProjections FourierReconstruction FourierRadialConstraints RadialMonomialMean
open RadialExteriorOperator ExteriorTaylorCoefficients

def error (η:ℝ) (V:Plane→Plane) (b:Plane) (f:ℤ→ℂ):Plane:=
  (∫y:Plane,RadialAreaCentroid.density (profile f) y • V (b+η • y))-V b

theorem scaled_error {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4):
    Integrable (fun y:Plane=>RadialAreaCentroid.density (profile f) y • V (b+η • y)) volume ∧
    η • error η V b f=mean η V b f-η • V b := by
  have hI:=RadialExteriorFieldDifference.integrable_mean_local hf hs hV hball hη hηR
  have hRow:Integrable (fun y:Plane=>RadialAreaCentroid.density (profile f) y • V (b+η • y)) volume:=by
    apply (hI.smul η⁻¹).congr
    filter_upwards [] with y
    simp only [Pi.smul_apply]
    rw [smul_comm η⁻¹ (RadialAreaCentroid.density (profile f) y),inv_smul_smul₀ hη.ne']
  refine ⟨hRow,?_⟩
  rw [error,smul_sub,←integral_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  exact smul_comm η (RadialAreaCentroid.density (profile f) y) _

theorem chart_error_series {ρ:ℝ} (hρ:0≤ρ) (g:Space ℤ) (hg:‖g‖≤1/64)
    (hgl:low g=0) (hgr:WienerReality.reality g=g)
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ g
    Integrable (fun y:Plane=>RadialAreaCentroid.density (profile f) y • V (b+η • y)) volume ∧
    Summable (fun n=>‖normalizedCoefficient η V b (n+2)*momentCoefficient f (n+2)‖) ∧
    η • error η V b f=∑'n,normalizedCoefficient η V b (n+2)*momentCoefficient f (n+2) := by
  dsimp only
  have hc:=WienerAreaChart.coordinate_spec hρ g hg
  have hf:Summable (fun m=>‖WienerAreaChartGeometry.radialCoefficients hρ g m‖):=
    WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hs:(∑'m,‖WienerAreaChartGeometry.radialCoefficients hρ g m‖)<1:=
    WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g)
      (by linarith only [hc.1,hg])
  have hScale:=scaled_error hf hs hV.continuousOn hball hη hηR
  have hMean:=RadialExteriorMean.chart_exterior_mean hρ g hg hgl hgr hS hV hdiv hcurl hR hball hA hη hηR
  refine ⟨hScale.1,hMean.2.2.1,?_⟩
  rw [hScale.2]
  change (∫y:Plane,RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y •
    (η • V (b+η • y)))-η • V b=_
  rw [hMean.2.2.2,add_sub_cancel_left]

theorem chart_graph_difference {ρ:ℝ} (hρ:0≤ρ) (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    ‖error η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      error η V b (WienerAreaChartGeometry.radialCoefficients hρ h)‖≤96*A*η^2/R*‖g-h‖ := by
  have hG:=chart_error_series hρ g hg hgl hgr hS hV hdiv hcurl hR hball hA hη hηR
  have hH:=chart_error_series hρ h hh hhl hhr hS hV hdiv hcurl hR hball hA hη hηR
  have hTail:=ExteriorQuadraticCoefficientTail.normalized_quadratic_sum hS hV hdiv hcurl hR hball hA hη hηR
  let F (n:ℕ):ℂ:=normalizedCoefficient η V b (n+2)*momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) (n+2)
  let G (n:ℕ):ℂ:=normalizedCoefficient η V b (n+2)*momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ h) (n+2)
  let E (n:ℕ):ℝ:=(2:ℝ)^(n+2)*‖normalizedCoefficient η V b (n+2)‖
  have hpoint (n:ℕ):‖F n-G n‖≤(12*‖g-h‖)*E n:=by
    simp only [F,G,←mul_sub,norm_mul]
    have hb:=mul_le_mul_of_nonneg_left
      (RadialMomentDifference.chart_moment_difference hρ g h hg hh hgr hhr (n+2))
      (norm_nonneg (normalizedCoefficient η V b (n+2)))
    exact hb.trans_eq (by dsimp only [E]; ring)
  have hn:Summable (fun n=>‖F n-G n‖):=
    (hTail.1.mul_left (12*‖g-h‖)).of_nonneg_of_le (fun _=>norm_nonneg _) hpoint
  have hF:Summable F:=hG.2.1.of_norm
  have hGG:Summable G:=hH.2.1.of_norm
  have hBound:‖η • (error η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      error η V b (WienerAreaChartGeometry.radialCoefficients hρ h))‖≤(12*‖g-h‖)*(8*A*η^3/R):=by
    rw [smul_sub,hG.2.2,hH.2.2,←hF.tsum_sub hGG]
    exact (norm_tsum_le_tsum_norm hn).trans ((Summable.tsum_le_tsum hpoint hn
      (hTail.1.mul_left _)).trans ((hTail.1.tsum_mul_left _).le.trans
        (mul_le_mul_of_nonneg_left hTail.2 (by positivity))))
  rw [norm_smul,Real.norm_of_nonneg hη.le] at hBound
  apply (mul_le_mul_iff_right₀ hη).mp
  exact hBound.trans_eq (by ring)


theorem disk_error {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    error η V b (0:ℤ→ℂ)=0 := by
  have hScl:=(scaled_error (f:=0) (by simp) (by simp) hV.continuousOn hball hη hηR).2
  have hd:=DiskExteriorMean.exterior_mean hS hV hdiv hcurl hR hball hA hη hηR
  have hM:mean η V b (0:ℤ→ℂ)=η • V b:=by simpa only [mean,DiskExteriorMean.density_zero] using hd.2
  rw [hM,sub_self] at hScl
  exact (smul_eq_zero.mp hScl).resolve_left hη.ne'

theorem chart_error_bound {ρ:ℝ} (hρ:0≤ρ) (g:Space ℤ) (hg:‖g‖≤1/64)
    (hgl:low g=0) (hgr:WienerReality.reality g=g)
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    ‖error η V b (WienerAreaChartGeometry.radialCoefficients hρ g)‖≤96*A*η^2/R*‖g‖ := by
  have hb:=chart_graph_difference hρ g (0:Space ℤ) hg (by norm_num) hgl (by rw [map_zero])
    hgr WienerReality.realLinear.map_zero hS hV hdiv hcurl hR hball hA hη hηR
  simpa only [WienerGalerkinDiskState.radial_zero hρ,disk_error hS hV hdiv hcurl hR hball hA hη hηR,
    sub_zero] using hb

theorem error_sub {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V W:Plane→Plane} (hV:ContinuousOn V S) (hW:ContinuousOn W S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4):
    error η (fun x=>V x-W x) b f=error η V b f-error η W b f := by
  have hI:=(scaled_error hf hs hV hball hη hηR).1
  have hJ:=(scaled_error hf hs hW hball hη hηR).1
  simp only [error,smul_sub]
  rw [integral_sub hI hJ]
  abel

theorem chart_field_difference {ρ:ℝ} (hρ:0≤ρ) (g:Space ℤ) (hg:‖g‖≤1/64)
    (hgl:low g=0) (hgr:WienerReality.reality g=g)
    {S:Set Plane} (hS:IsOpen S) {V W:Plane→Plane} (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W S)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈S,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x-fderiv ℝ W x‖≤A) (hη:0<η) (hηR:η≤R/4):
    ‖error η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      error η W b (WienerAreaChartGeometry.radialCoefficients hρ g)‖≤96*A*η^2/R*‖g‖ := by
  have hd (x:Plane) (hx:x∈S):fderiv ℝ (fun x=>V x-W x) x=fderiv ℝ V x-fderiv ℝ W x:=
    fderiv_sub ((hV x hx).differentiableAt (hS.mem_nhds hx)) ((hW x hx).differentiableAt (hS.mem_nhds hx))
  have hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (fun x=>V x-W x) x)=0:=by
    intro x hx
    rw [hd x hx,map_sub,hdivV x hx,hdivW x hx,sub_self]
  have hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ (fun x=>V x-W x) x)=0:=by
    intro x hx
    rw [hd x hx,map_sub,hcurlV x hx,hcurlW x hx,sub_self]
  have hAd:∀x∈sphere b R,‖fderiv ℝ (fun x=>V x-W x) x‖≤A:=by
    intro x hx
    rw [hd x (hball (sphere_subset_closedBall hx))]
    exact hA x hx
  have hb:=chart_error_bound hρ g hg hgl hgr hS (hV.sub hW) hdiv hcurl hR hball hAd hη hηR
  have hc:=WienerAreaChart.coordinate_spec hρ g hg
  have hf:Summable (fun m=>‖WienerAreaChartGeometry.radialCoefficients hρ g m‖):=
    WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hs:(∑'m,‖WienerAreaChartGeometry.radialCoefficients hρ g m‖)<1:=
    WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g)
      (by linarith only [hc.1,hg])
  erw [error_sub hf hs hV.continuousOn hW.continuousOn hball hη hηR] at hb
  exact hb

end EulerLean.Patch.RadialExteriorAveragingError
