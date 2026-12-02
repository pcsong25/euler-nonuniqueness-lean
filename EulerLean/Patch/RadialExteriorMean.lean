/-
Actual local antiholomorphic exterior-field means, source PDF85.
The coefficients are genuine complex derivatives of the conjugate-output
field. Actual zero divergence/curl and local differentiability derive its
Taylor expansion; a genuine spatial differential bound gives summability.
The source eta^(n+1) factors are proved before density-weighted integration.
Outside the actual radial domain the weighted terms vanish, so no global
Taylor expansion or exterior extension is needed. The SAME real area-chart
patch has actual unit mass and C1=0, yielding the stated probability mean.
No supplied mean expansion, prescribed centroid path, temporal derivative,
exterior-feedback equation, or coupled contour solution is assumed.
-/
import EulerLean.Patch.RadialSeriesMean
import EulerLean.Patch.ExteriorTaylorCoefficients

noncomputable section
namespace EulerLean.Patch.RadialExteriorMean
open Set MeasureTheory Metric ExteriorTaylorCoefficients RadialMonomialMean
open RadialSeriesMean FourierRadialConstraints Euler.PlanarDivCurl Euler.PlanarConvection

theorem normalized_series_summable {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    Summable (fun n:ℕ => (2:ℝ)^n*‖normalizedCoefficient η V b n‖) := by
  have hh := (normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR).1
  exact (summable_nat_add_iff 1).mp hh

theorem normalized_hasSum {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b y : Plane} {R η : ℝ} (hball : closedBall b R⊆S)
    (hη : 0<η) (hηR : η≤R/4) (hy : ‖y‖<2) :
    HasSum (fun n => normalizedCoefficient η V b n*(star y)^n) (η • V (b+η • y)) := by
  have hz : ‖η • y‖<R := by
    rw [norm_smul,Real.norm_of_nonneg hη.le]
    nlinarith only [hηR,hy,hη]
  have hh := (hasSum_antiholomorphic hS hV hdiv hcurl hball hz).const_smul η
  convert hh using 1
  funext n
  simp only [normalizedCoefficient,Complex.real_smul,star_mul,Complex.star_def,
    Complex.conj_ofReal,mul_pow,pow_succ]
  ring

theorem profile_exterior_integral {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m,f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1)
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    Integrable (fun y:Plane => RadialAreaCentroid.density (profile f) y •
      (η • V (b+η • y))) volume ∧
      Summable (fun n => ‖normalizedCoefficient η V b n*momentCoefficient f n‖) ∧
      HasSum (fun n => normalizedCoefficient η V b n*momentCoefficient f n)
        (∫ y:Plane,RadialAreaCentroid.density (profile f) y • (η • V (b+η • y))) := by
  have hc := normalized_series_summable hS hV hdiv hcurl hR hball hA hη hηR
  have hh := profile_series_integral hf hr hs (normalizedCoefficient η V b) hc
  have he (y : Plane) : RadialAreaCentroid.density (profile f) y • (η • V (b+η • y))=
      ∑' n,RadialAreaCentroid.density (profile f) y •
        (normalizedCoefficient η V b n*(star y)^n) := by
    by_cases hy : y∈RadialDomain.domain (profile f)
    · have hn : ‖y‖<2 := hy.trans (profile_lt_two hf hs (Complex.arg y))
      exact ((normalized_hasSum hS hV hdiv hcurl hball hη hηR hn).const_smul
        (RadialAreaCentroid.density (profile f) y)).tsum_eq.symm
    · simp only [RadialAreaCentroid.density,indicator_of_notMem hy,zero_smul,tsum_zero]
  have hEq := funext he
  rw [hEq]
  exact ⟨hh.1,summable_moment_series hf hr hs (normalizedCoefficient η V b) hc,hh.2⟩

theorem chart_exterior_mean {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hreal : WienerReality.reality g=g)
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    let μ := RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))
    Integrable (fun y:Plane => μ y • (η • V (b+η • y))) volume ∧
      (∫ y:Plane,μ y)=1 ∧
      Summable (fun n => ‖normalizedCoefficient η V b (n+2)*
        momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) (n+2)‖) ∧
      (∫ y:Plane,μ y • (η • V (b+η • y)))=η • V b+
        ∑' n,normalizedCoefficient η V b (n+2)*
          momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) (n+2) := by
  dsimp only
  have hc := WienerAreaChart.coordinate_spec hρ g hg
  have hv : ‖WienerAreaChart.coordinate hρ g‖≤1/16 := by linarith only [hc.1,hg]
  have hf := WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hr := WienerAreaChartGeometry.radial_reality hρ g hg hreal
  have hs := WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g) hv
  have hh := profile_exterior_integral hf hr hs hS hV hdiv hcurl hR hball hA hη hηR
  have ht := (hasSum_nat_add_iff' 2).mpr hh.2.2
  have hzero := chart_moment_zero hρ g hg hgl hreal
  have hone := chart_moment_one hρ g hg hgl hreal
  have htail := (summable_nat_add_iff 2).mpr hh.2.1
  refine ⟨hh.1,(WienerAreaChartGeometry.unit_mass hρ g hg hgl hreal).2,htail,?_⟩
  change momentCoefficient (WienerRadialChart.shapeCoefficients hρ (WienerAreaChart.coordinate hρ g)) 0=1 at hzero
  change momentCoefficient (WienerRadialChart.shapeCoefficients hρ (WienerAreaChart.coordinate hρ g)) 1=0 at hone
  have htEq := ht.tsum_eq
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hzero,hone,mul_one,mul_zero,add_zero] at htEq
  have hzeroCoefficient : normalizedCoefficient η V b 0=η • V b := by
    simp only [normalizedCoefficient,Nat.zero_add,pow_one,coefficient_zero,Complex.real_smul]
  rw [hzeroCoefficient] at htEq
  exact (sub_eq_iff_eq_add.mp htEq.symm).trans (add_comm _ _)

end EulerLean.Patch.RadialExteriorMean
