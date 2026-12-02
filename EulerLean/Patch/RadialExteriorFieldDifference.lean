/-
Actual fixed-graph exterior-field difference, source (7.19), PDF85--88.
Local continuity and the genuine bounded radial density first prove BOTH
weighted mean rows integrable. The mean and full area-normal operator
therefore commute with field subtraction. Both actual angular rows are
integrable before their Fourier integrals are subtracted.

The physical difference V-W is genuinely divergence-free and curl-free.
Applying its actual Cauchy bound gives the FULL Fourier difference norm
<=2000*DeltaA*eta^2*(1+||g||_2) for the SAME actual area chart. Only the
instantaneous derivative difference enters this quantitative bound; no
individual derivative bound or derivative of DeltaA is assumed. No time
evolution, contour transport or proportional dynamics is asserted.
-/
import EulerLean.Patch.RadialExteriorSeriesDifference

noncomputable section
namespace EulerLean.Patch.RadialExteriorFieldDifference
open Set Filter MeasureTheory Metric Euler CircularMultiplier WeightedWienerSpace
open WienerProjections FourierReconstruction RadialExteriorOperator FourierRadialConstraints RadialSeriesMean
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)
local notation "Haar"=>(AddCircle.haarAddCircle:Measure 𝕋)

theorem integrable_mean_local {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖))
    (hs:(∑'m,‖f m‖)<1) {S:Set Plane} {V:Plane→Plane} (hV:ContinuousOn V S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4):
    Integrable (fun y:Plane=>RadialAreaCentroid.density (profile f) y • (η • V (b+η • y))) volume := by
  have hTop:=memLp_density (continuous_profile f) ⊤
  have hsupport:∀ᵐ y:Plane ∂volume,y∉closedBall (0:Plane) 2→RadialAreaCentroid.density (profile f) y=0:=by
    filter_upwards [] with y hy
    apply indicator_of_notMem
    intro hd
    apply hy
    rw [mem_closedBall,dist_zero_right]
    exact hd.le.trans (profile_lt_two hf hs (Complex.arg y)).le
  have hAff:Continuous (fun y:Plane=>b+η • y):=continuous_const.add (continuous_id.const_smul η)
  have hMaps:MapsTo (fun y:Plane=>b+η • y) (closedBall (0:Plane) 2) S:=by
    intro y hy
    apply hball
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
    rw [mem_closedBall,dist_zero_right] at hy
    nlinarith only [hy,hη,hηR]
  have hF:ContinuousOn (fun y:Plane=>η • V (b+η • y)) (closedBall (0:Plane) 2):=
    (hV.comp hAff.continuousOn hMaps).const_smul η
  exact CenteredDensityEstimate.integrable_weighted hTop hsupport hF

theorem mean_sub {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V W:Plane→Plane} (hV:ContinuousOn V S) (hW:ContinuousOn W S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4):
    mean η (fun x=>V x-W x) b f=mean η V b f-mean η W b f := by
  have hI:=integrable_mean_local hf hs hV hball hη hηR
  have hJ:=integrable_mean_local hf hs hW hball hη hηR
  simp only [mean,smul_sub]
  exact integral_sub hI hJ

theorem areaNormal_sub {f:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖)) (hs:(∑'m,‖f m‖)<1)
    {S:Set Plane} {V W:Plane→Plane} (hV:ContinuousOn V S) (hW:ContinuousOn W S)
    {b:Plane} {R η:ℝ} (hball:closedBall b R⊆S) (hη:0<η) (hηR:η≤R/4) (θ:𝕋):
    areaNormal η (fun x=>V x-W x) b f θ=areaNormal η V b f θ-areaNormal η W b f θ := by
  simp only [areaNormal,deRotated,mean_sub hf hs hV hW hball hη hηR,smul_sub,mul_sub,
    Complex.sub_re,Complex.sub_im]
  ring

theorem actual_fourier_field_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S:Set Plane} (hS:IsOpen S) {V W:Plane→Plane} (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W S)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈S,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x-fderiv ℝ W x‖≤A) (hη:0<η) (hηR:η≤R/4):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    let D:=fourierCoeff (fun θ:𝕋=>(areaNormal η V b f θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(areaNormal η W b f θ:ℂ))
    Summable (fun m=>weight ρ 1 m*‖D m‖) ∧
    wienerNorm ρ 1 D≤2000*A*η^2*(1+wienerNorm ρ 2 (coefficients (weight ρ 1) g)) := by
  dsimp only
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
  have hBound:=RadialExteriorSeries.actual_source_bound hρ0 hρ g hg hgl hgr hg2
    hS (hV.sub hW) hdiv hcurl hR hball hAd hη hηR
  have hCoeff:=funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ g hg hgl hgr hg2
    hS (hV.sub hW) hdiv hcurl hR hball hAd hη hηR)
  have hc:=WienerAreaChart.coordinate_spec hρ0 g hg
  have hf:Summable (fun m=>‖WienerAreaChartGeometry.radialCoefficients hρ0 g m‖):=
    WienerRadialChart.coefficient_summability hρ0 (WienerAreaChart.coordinate hρ0 g)
  have hs:(∑'m,‖WienerAreaChartGeometry.radialCoefficients hρ0 g m‖)<1:=
    WienerRadialChart.coefficient_sum_small hρ0 (WienerAreaChart.coordinate hρ0 g)
    (by linarith only [hc.1,hg])
  have hI:=integrable_areaNormal hf hs hV.continuousOn hball hη hηR
  have hJ:=integrable_areaNormal hf hs hW.continuousOn hball hη hηR
  have he:(fun θ:𝕋=>(areaNormal η (fun x=>V x-W x) b
      (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))=
      (fun θ:𝕋=>(areaNormal η V b (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ)-
        (areaNormal η W b (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ)):=by
    funext θ
    rw [areaNormal_sub hf hs hV.continuousOn hW.continuousOn hball hη hηR,Complex.ofReal_sub]
  have heF:fourierCoeff (fun θ:𝕋=>(areaNormal η (fun x=>V x-W x) b
      (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))=
      fourierCoeff (fun θ:𝕋=>(areaNormal η V b (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(areaNormal η W b (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ)):=by
    funext m
    rw [he]
    simp only [fourierCoeff,smul_sub,Pi.sub_apply]
    exact integral_sub (hI.fourier_smul (-m)) (hJ.fourier_smul (-m))
  rw [←heF]
  erw [hCoeff]
  exact hBound.2

end EulerLean.Patch.RadialExteriorFieldDifference
