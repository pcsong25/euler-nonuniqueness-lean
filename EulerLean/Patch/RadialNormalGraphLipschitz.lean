/-
Actual joint center/graph dependence of the exterior area-normal operator,
source PDF85-86. Genuine W1 coefficient and frequency sums control both
the actual radius and its actual angular slope, including their differences.
The SAME centered unit-mass chart cancels the constant exterior field.
Local MVT and the actual Taylor-moment mean difference then give a joint
bound with eta*A on centers and eta^2*A on graphs. No assigned normal-field
Lipschitz bound, centroid orbit, time regularity or Galerkin solution is used.
-/
import EulerLean.Patch.RadialCenteredExteriorBound

noncomputable section
namespace EulerLean.Patch.RadialNormalGraphLipschitz
open Set MeasureTheory Metric Euler RadialExteriorOperator RadialMonomialMean CircularMultiplier
open FourierReconstruction FourierAngularDerivative WienerNormalRemainder
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

theorem norm_reconstruct_le {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m*‖f m‖)) (θ : 𝕋) :
    ‖reconstruct f θ‖≤wienerNorm ρ 1 f := by
  have hplain := (CircularLogSeriesVelocity.summability_of_weighted hρ hf).1
  exact (norm_apply_le hplain θ).trans (Summable.tsum_le_tsum
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m)) hplain hf)

theorem norm_reconstruct_derivative_le {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m*‖f m‖)) (θ : 𝕋) :
    ‖reconstruct (derivativeCoefficients f) θ‖≤wienerNorm ρ 1 f := by
  have hd := derivative_weighted 0 hf
  have hplain := summable_derivativeCoefficients (CircularLogSeriesVelocity.summability_of_weighted hρ hf).2
  exact (norm_apply_le hplain θ).trans ((Summable.tsum_le_tsum
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 0 m))
      hplain hd.1).trans hd.2)

theorem chart_geometry_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (θ : 𝕋) :
    let f := WienerAreaChartGeometry.radialCoefficients hρ g
    let j := WienerAreaChartGeometry.radialCoefficients hρ h
    |radius f θ-radius j θ|≤3*‖g-h‖ ∧ |slope f θ-slope j θ|≤3*‖g-h‖ := by
  dsimp only
  let f := WienerAreaChartGeometry.radialCoefficients hρ g
  let j := WienerAreaChartGeometry.radialCoefficients hρ h
  have hF := WienerAreaChartRegularity.radial_first_order hρ g hg
  have hJ := WienerAreaChartRegularity.radial_first_order hρ h hh
  have hd := WienerAreaChartDifference.radial_difference_first_order hρ g h hg hh
  have hf := (CircularLogSeriesVelocity.summability_of_weighted hρ hF.1).1
  have hj := (CircularLogSeriesVelocity.summability_of_weighted hρ hJ.1).1
  have hfd := summable_derivativeCoefficients (CircularLogSeriesVelocity.summability_of_weighted hρ hF.1).2
  have hjd := summable_derivativeCoefficients (CircularLogSeriesVelocity.summability_of_weighted hρ hJ.1).2
  have he : derivativeCoefficients (f-j)=derivativeCoefficients f-derivativeCoefficients j := by
    funext m
    simp only [derivativeCoefficients,Pi.sub_apply,mul_sub]
  constructor
  · have hb := norm_reconstruct_le hρ hd.1 θ
    rw [WienerTimeFourierLimit.reconstruct_sub hf hj,ContinuousMap.sub_apply] at hb
    have hr := Complex.abs_re_le_norm (reconstruct f θ-reconstruct j θ)
    change |(1+(reconstruct f θ).re)-(1+(reconstruct j θ).re)|≤_
    simpa only [add_sub_add_left_eq_sub,Complex.sub_re] using (hr.trans hb).trans hd.2
  · have hb := norm_reconstruct_derivative_le hρ hd.1 θ
    change ‖reconstruct (derivativeCoefficients (f-j)) θ‖≤_ at hb
    rw [he,WienerTimeFourierLimit.reconstruct_sub hfd hjd,ContinuousMap.sub_apply] at hb
    exact ((Complex.abs_re_le_norm (reconstruct (derivativeCoefficients f) θ-
      reconstruct (derivativeCoefficients j) θ)).trans hb).trans hd.2

theorem chart_slope_bound {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (θ : 𝕋) :
    |slope (WienerAreaChartGeometry.radialCoefficients hρ g) θ|≤1 := by
  have hf := WienerAreaChartRegularity.radial_first_order hρ g hg
  exact ((Complex.abs_re_le_norm _).trans (norm_reconstruct_derivative_le hρ hf.1 θ)).trans
    (hf.2.2.trans (by norm_num))

theorem chart_deRotated_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgl : WienerProjections.low g=0) (hhl : WienerProjections.low h=0)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (θ : 𝕋) :
    ‖deRotated η V b (WienerAreaChartGeometry.radialCoefficients hρ g) θ-
      deRotated η V c (WienerAreaChartGeometry.radialCoefficients hρ h) θ‖≤
        2*η*A*‖b-c‖+51*A*η^2*‖g-h‖ := by
  let f := WienerAreaChartGeometry.radialCoefficients hρ g
  let j := WienerAreaChartGeometry.radialCoefficients hρ h
  have hdata (v : WeightedWienerSpace.Space ℤ) (hv : ‖v‖≤1/64) :
      Summable (fun m => ‖WienerAreaChartGeometry.radialCoefficients hρ v m‖) ∧
        (∑' m,‖WienerAreaChartGeometry.radialCoefficients hρ v m‖)<1 := by
    have hc := WienerAreaChart.coordinate_spec hρ v hv
    exact ⟨WienerRadialChart.coefficient_summability hρ _,WienerRadialChart.coefficient_sum_small hρ _
      (by linarith only [hc.1,hv])⟩
  have hf := hdata g hg
  have hj := hdata h hh
  have hA0 : 0≤A := (norm_nonneg (fderiv ℝ V b)).trans (hA b (hballb (mem_closedBall_self hR.le)))
  have hgeo := chart_geometry_difference hρ g h hg hh θ
  have hspace : ‖boundary η b f θ-boundary η c j θ‖≤‖b-c‖+3*η*‖g-h‖ := by
    have he : boundary η b f θ-boundary η c j θ=(b-c)+η • ((radius f θ-radius j θ) • fourier 1 θ) := by
      dsimp only [boundary]
      module
    rw [he]
    calc
      _ ≤ ‖b-c‖+‖η • ((radius f θ-radius j θ) • fourier 1 θ)‖ := norm_add_le _ _
      _ = ‖b-c‖+η*|radius f θ-radius j θ| := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg hη.le,Real.norm_eq_abs]
        simp only [fourier_apply,Circle.norm_coe,mul_one]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hgeo.1 hη.le]
  have hvelocity : ‖η • V (boundary η b f θ)-η • V (boundary η c j θ)‖≤
      η*A*‖b-c‖+3*A*η^2*‖g-h‖ := by
    have hd := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hV x hx).differentiableAt (hS.mem_nhds hx)) hA
      (boundary_mem hj.1 hj.2 hballc hη hηR θ) (boundary_mem hf.1 hf.2 hballb hη hηR θ)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hη.le]
    calc
      _ ≤ η*(A*‖boundary η b f θ-boundary η c j θ‖) := mul_le_mul_of_nonneg_left hd hη.le
      _ ≤ η*(A*(‖b-c‖+3*η*‖g-h‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hspace hA0) hη.le
      _ = _ := by ring
  have hmean := RadialMeanGraphLipschitz.chart_joint_difference hρ g h hg hh hgl hhl hgr hhr
    hS hconv hV hdiv hcurl hR hballb hballc hA hη hηR
  change ‖deRotated η V b f θ-deRotated η V c j θ‖≤_
  have he : deRotated η V b f θ-deRotated η V c j θ=
      fourier (-1) θ*((η • V (boundary η b f θ)-η • V (boundary η c j θ))-
        (mean η V b f-mean η V c j)) := by
    dsimp only [deRotated]
    ring
  rw [he,norm_mul]
  simp only [fourier_apply,Circle.norm_coe,one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add hvelocity hmean).trans_eq (by ring))

theorem chart_areaNormal_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgl : WienerProjections.low g=0) (hhl : WienerProjections.low h=0)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (θ : 𝕋) :
    |areaNormal η V b (WienerAreaChartGeometry.radialCoefficients hρ g) θ-
      areaNormal η V c (WienerAreaChartGeometry.radialCoefficients hρ h) θ|≤
        192*A*(η*‖b-c‖+η^2*‖g-h‖) := by
  let f := WienerAreaChartGeometry.radialCoefficients hρ g
  let j := WienerAreaChartGeometry.radialCoefficients hρ h
  let W := deRotated η V b f θ
  let Z := deRotated η V c j θ
  let D := 2*η*A*‖b-c‖+51*A*η^2*‖g-h‖
  have hA0 : 0≤A := (norm_nonneg (fderiv ℝ V b)).trans (hA b (hballb (mem_closedBall_self hR.le)))
  have hD0 : 0≤D := by dsimp only [D]; positivity
  have hd : ‖W-Z‖≤D := chart_deRotated_difference hρ g h hg hh hgl hhl hgr hhr
    hS hconv hV hdiv hcurl hR hballb hballc hA hη hηR θ
  have hw : ‖W‖≤4*A*η^2 := (RadialCenteredExteriorBound.chart_bounds hρ g hg hgl hgr
    hS hconv hV hdiv hcurl hR hballb hA hη hηR).2.2 θ
  have hgeom := chart_geometry_difference hρ g h hg hh θ
  have hs := chart_slope_bound hρ h hh θ
  have hr : |radius j θ|≤2 := by
    have hc := WienerAreaChart.coordinate_spec hρ h hh
    have hplain := WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ h)
    have hsmall := WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ h)
      (by linarith only [hc.1,hh] : ‖WienerAreaChart.coordinate hρ h‖≤1/16)
    have hb : 0<radius j θ ∧ radius j θ<2 := radius_bounds hplain hsmall θ
    rw [abs_of_pos hb.1]
    exact hb.2.le
  have hprod (a b u v : ℝ) : |a*u-b*v|≤|a-b| *|u|+|b| *|u-v| := by
    calc
      _ = |(a-b)*u+b*(u-v)| := by congr 1; ring
      _ ≤ |(a-b)*u|+|b*(u-v)| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_mul]
  have hreal : |W.re-Z.re|≤D := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (W-Z)).trans hd
  have himag : |W.im-Z.im|≤D := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (W-Z)).trans hd
  have hre : |radius f θ*W.re-radius j θ*Z.re|≤(3*‖g-h‖)*(4*A*η^2)+2*D := by
    calc
      _ ≤ |radius f θ-radius j θ| *|W.re|+|radius j θ| *|W.re-Z.re| := hprod _ _ _ _
      _ ≤ _ := add_le_add
        (mul_le_mul hgeom.1 ((Complex.abs_re_le_norm W).trans hw) (abs_nonneg _) (by positivity))
        (mul_le_mul hr hreal (abs_nonneg _) (by norm_num))
  have him : |slope f θ*W.im-slope j θ*Z.im|≤(3*‖g-h‖)*(4*A*η^2)+D := by
    calc
      _ ≤ |slope f θ-slope j θ| *|W.im|+|slope j θ| *|W.im-Z.im| := hprod _ _ _ _
      _ ≤ (3*‖g-h‖)*(4*A*η^2)+1*D := add_le_add
        (mul_le_mul hgeom.2 ((Complex.abs_im_le_norm W).trans hw) (abs_nonneg _) (by positivity))
        (mul_le_mul hs himag (abs_nonneg _) (by norm_num))
      _ = _ := by rw [one_mul]
  change |(radius f θ*W.re-slope f θ*W.im)-(radius j θ*Z.re-slope j θ*Z.im)|≤_
  calc
    _ = |(radius f θ*W.re-radius j θ*Z.re)-(slope f θ*W.im-slope j θ*Z.im)| := by congr 1; ring
    _ ≤ |radius f θ*W.re-radius j θ*Z.re|+|slope f θ*W.im-slope j θ*Z.im| := abs_sub _ _
    _ ≤ ((3*‖g-h‖)*(4*A*η^2)+2*D)+((3*‖g-h‖)*(4*A*η^2)+D) := add_le_add hre him
    _ ≤ _ := by dsimp only [D]; nlinarith only [mul_nonneg hA0 (mul_nonneg hη.le (norm_nonneg (b-c))),
        mul_nonneg hA0 (mul_nonneg (sq_nonneg η) (norm_nonneg (g-h)))]

end EulerLean.Patch.RadialNormalGraphLipschitz
