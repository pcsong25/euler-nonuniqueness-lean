/-
Actual exterior normal forcing from its convergent monomial coefficients,
source PDF85. Genuine weighted Banach summation precedes evaluation. The
physical local Taylor series and the actual pi^-1 DOMAIN mean are both
summed before subtracting the mean and applying the common exp(-i theta)
phase. Only the SAME unit-mass chart discards the constant monomial.
No prescribed centroid, forcing identity, time evolution or cutoff-uniform
lifetime is an input. The actual Galerkin evolution remains separate.
-/
import EulerLean.Patch.RadialExteriorSeries
import EulerLean.Patch.WienerAngularEvaluation

noncomputable section
namespace EulerLean.Patch.RadialExteriorSeriesValue
open Set Filter MeasureTheory Euler CircularMultiplier FourierReconstruction
open WienerProjections WienerLogSeries WienerNormalRemainder WeightedWienerSpace WienerAngularEvaluation
open RadialExteriorMonomial RadialExteriorMonomialBounds RadialExteriorOperator RadialMonomialMean
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

theorem hasSum_reconstruction {ρ : ℝ} (hρ : 0≤ρ) (F : ℕ → ℤ → ℂ)
    (hF : ∀ n, Summable (fun m => weight ρ 1 m*‖F n m‖))
    (hn : Summable (fun n => wienerNorm ρ 1 (F n))) (θ : 𝕋) :
    HasSum (fun n => reconstruct (F n) θ) (reconstruct (fun m => ∑' n,F n m) θ) := by
  let A : ℕ → Space ℤ := fun n => ofCoefficients (weight_pos ρ 1) (F n) (hF n)
  have heNorm (n : ℕ) : ‖A n‖=wienerNorm ρ 1 (F n) := by
    rw [norm_eq_weighted_sum (weight_pos ρ 1),coefficients_ofCoefficients]
    rfl
  have hA : Summable A := hn.of_norm_bounded (fun n => (heNorm n).le)
  have hcoef : coefficients (weight ρ 1) (∑' n,A n)=(fun m => ∑' n,F n m) := by
    funext m
    change coefficientCLM (weight ρ 1) m (∑' n,A n)=_
    rw [(coefficientCLM (weight ρ 1) m).map_tsum hA]
    exact tsum_congr (fun n => congrFun (coefficients_ofCoefficients (weight_pos ρ 1) (F n) (hF n)) m)
  have hh := (evaluation (weight ρ 1) (one_le_weight hρ 1) θ).hasSum hA.hasSum
  simpa only [evaluation_apply,A,coefficients_ofCoefficients,hcoef] using hh

theorem hasSum_actual_normals {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m*‖f m‖))
    (hr : ∀ m,f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1)
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀ x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (θ : 𝕋) :
    HasSum (fun n => reconstruct (normalCoefficients
      (ExteriorTaylorCoefficients.normalizedCoefficient η V b n) f n) θ)
      (areaNormal η V b f θ:ℂ) := by
  have hf1 := (summable_lower (k:=1) hf).1
  have hp := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1).1
  let y : Plane := radius f θ • fourier 1 θ
  have hy : ‖y‖<2 := by
    rw [show y=radius f θ • fourier 1 θ from rfl,norm_smul,
      Real.norm_of_nonneg (radius_bounds hp hs θ).1.le]
    simpa only [fourier_apply,Circle.norm_coe,mul_one] using (radius_bounds hp hs θ).2
  have hb := RadialExteriorMean.normalized_hasSum hS hV hdiv hcurl hball hη hηR hy
  have hm := (RadialExteriorMean.profile_exterior_integral hp hr hs hS hV hdiv hcurl
    hR hball hA hη hηR).2.2
  have hd := ((hb.sub hm).mul_left (fourier (-1) θ)).mul_left
    ((radius f θ:ℂ)+Complex.I*(slope f θ:ℂ))
  have hh := (Complex.ofRealCLM.comp Complex.reCLM).hasSum hd
  convert! hh using 1
  · funext n
    rw [reconstruct_normal hρ hf hr hs]
    simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.reCLM_apply]
    simp only [areaNormal,deRotated,(actual_mean hp hr hs _ n).2,one_smul]
    simp only [y,boundary,one_smul,zero_add]
    congr 1
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  · simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.reCLM_apply]
    simp only [areaNormal,deRotated,mean,boundary,y]
    congr 1
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring


theorem chart_reconstruction {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4)
    (g : Space ℤ) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀ x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (θ : 𝕋) :
    let f := WienerAreaChartGeometry.radialCoefficients hρ0 g
    reconstruct (RadialExteriorSeries.forcingCoefficients
      (ExteriorTaylorCoefficients.normalizedCoefficient η V b) f) θ=(areaNormal η V b f θ:ℂ) := by
  dsimp only
  let f := WienerAreaChartGeometry.radialCoefficients hρ0 g
  let c := ExteriorTaylorCoefficients.normalizedCoefficient η V b
  let F (n : ℕ) := normalCoefficients (c (n+1)) f (n+1)
  let D := wienerNorm ρ 2 (coefficients (weight ρ 1) g)
  have hD : 0≤D := wienerNorm_nonneg _ _ _
  have hf := WienerAreaChartRegularity.radial_second_order hρ0 g hg hgl hg2
  have hf1 := WienerAreaChartRegularity.radial_first_order hρ0 g hg
  have hp := (CircularLogSeriesVelocity.summability_of_weighted hρ0 hf1.1).1
  have hs : (∑' m,‖f m‖)<1 := by
    have hle := Summable.tsum_le_tsum
      (fun m => le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ0 1 m)) hp hf1.1
    change (∑' m,‖f m‖)≤wienerNorm ρ 1 f at hle
    have hsmall := hle.trans hf1.2.1
    nlinarith only [hsmall,hg]
  have hr := WienerAreaChartGeometry.radial_reality hρ0 g hg hgr
  have hC := ExteriorTaylorCoefficients.normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR
  have hF (n : ℕ) := chart_normal_bound hρ0 hρ g hg hgl hgr hg2 (c (n+1)) (n+1)
  have hmajor (n : ℕ) : wienerNorm ρ 1 (F n)≤
      (500*(1+D))*((2:ℝ)^(n+1)*‖c (n+1)‖) := by
    apply (hF n).2.trans
    rw [RadialExteriorSeries.monomial_majorant (n+1) (c (n+1)) D]
    have hh := mul_le_mul_of_nonneg_right (RadialExteriorSeries.geometricWeight_le (n+1))
      (by positivity : 0≤((2:ℝ)^(n+1)*‖c (n+1)‖)*(1+D))
    nlinarith only [hh]
  have hn : Summable (fun n => wienerNorm ρ 1 (F n)) :=
    (hC.1.mul_left (500*(1+D))).of_nonneg_of_le (fun n => wienerNorm_nonneg _ _ _) hmajor
  have hrec := hasSum_reconstruction hρ0 F (fun n => (hF n).1) hn θ
  have hphysical := hasSum_actual_normals hρ0 hf.1 hr hs hS hV hdiv hcurl hR hball hA hη hηR θ
  have htail := (hasSum_nat_add_iff' 1).mpr hphysical
  have hz : reconstruct (normalCoefficients (c 0) f 0) θ=0 := by
    rw [chart_constant_eq_zero hρ0 g hg hgl hgr (c 0)]
    simp [reconstruct]
  simp only [Finset.sum_range_one] at htail
  change HasSum (fun n => reconstruct (F n) θ)
    ((areaNormal η V b f θ:ℂ)-reconstruct (normalCoefficients (c 0) f 0) θ) at htail
  rw [hz,sub_zero] at htail
  exact hrec.unique htail


theorem actual_fourier_coefficients {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4)
    (g : Space ℤ) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀ x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (m : ℤ) :
    let f := WienerAreaChartGeometry.radialCoefficients hρ0 g
    fourierCoeff (fun θ:𝕋 => (areaNormal η V b f θ:ℂ)) m=
      RadialExteriorSeries.forcingCoefficients (ExteriorTaylorCoefficients.normalizedCoefficient η V b) f m := by
  dsimp only
  have hs := RadialExteriorSeries.actual_source_bound hρ0 hρ g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR
  have hp := (CircularLogSeriesVelocity.summability_of_weighted hρ0 hs.2.1).1
  have he : (fun θ:𝕋 => (areaNormal η V b (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))=
      reconstruct (RadialExteriorSeries.forcingCoefficients
        (ExteriorTaylorCoefficients.normalizedCoefficient η V b) (WienerAreaChartGeometry.radialCoefficients hρ0 g)) :=
    funext (fun θ => (chart_reconstruction hρ0 hρ g hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR θ).symm)
  rw [he]
  exact fourierCoeff_reconstruct hp m

end EulerLean.Patch.RadialExteriorSeriesValue
