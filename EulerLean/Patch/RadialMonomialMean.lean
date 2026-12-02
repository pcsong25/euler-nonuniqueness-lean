/-
Actual anti-holomorphic monomial integrals for source PDF85 centroid means.
The density is literally1/pi times the indicator of the positive radial
DOMAIN. Genuine bounded-domain and weighted integrability precede the
proved polar/Fubini formula; radial integration supplies1/(n+2).
The circle probability-Haar normalization supplies the factor2, yielding
C_n=2/(n+2)*FourierCoeff((1+reconstruct(r))^(n+2),n).
For a generic profile this is an INTEGRAL, not an area-normalized average.
The SAME real area-chart patch has actual nonnegative density and unit
mass, so its integral IS the probability average; centering givesC1=0
and mass givesC0=1. No average, centroid orbit, Taylor series, exterior
field or contour evolution is supplied as an assumption.
-/
import EulerLean.Patch.WienerAreaChartGeometry

noncomputable section
namespace EulerLean.Patch.RadialMonomialMean
open Set MeasureTheory Metric Euler FourierRadialConstraints FourierReconstruction
open scoped Interval
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

theorem density_nonneg (R : ℝ → ℝ) (y : Plane) : 0≤RadialAreaCentroid.density R y := by
  by_cases hy : y∈RadialDomain.domain R
  · simp only [RadialAreaCentroid.density,indicator_of_mem hy]
    exact (inv_pos.mpr Real.pi_pos).le
  · simp only [RadialAreaCentroid.density,indicator_of_notMem hy,le_refl]

theorem integrable_weighted_monomial {R : ℝ → ℝ} (hR : Continuous R) (n : ℕ) :
    Integrable (fun y:Plane => RadialAreaCentroid.density R y • (star y)^n) volume := by
  have he : (fun y:Plane => RadialAreaCentroid.density R y • (star y)^n)=
      (RadialDomain.domain R).indicator (fun y:Plane => Real.pi⁻¹ • (star y)^n) := by
    funext y
    by_cases hy : y∈RadialDomain.domain R <;> simp only [RadialAreaCentroid.density,indicator,hy,↓reduceIte,zero_smul]
  rw [he]
  exact (RadialDomain.integrableOn_domain hR
    ((continuous_star.pow n).const_smul (Real.pi⁻¹:ℝ))).integrable_indicator (RadialDomain.measurableSet_domain hR)

theorem radial_monomial_integral (R : ℝ → ℝ) (θ : ℝ) (n : ℕ) :
    (∫ r in (0:ℝ)..R θ, r • (star (kernelCircle r θ))^n)=
      (1/(n+2):ℝ) • ((R θ)^(n+2) • (star (kernelCircle 1 θ))^n) := by
  have hk (r : ℝ) : kernelCircle r θ=r • kernelCircle 1 θ := by
    simpa only [one_mul,one_smul] using RadialDomain.kernelCircle_mul 1 r θ
  have he : (fun r:ℝ => r • (star (kernelCircle r θ))^n)=
      fun r:ℝ => r^(n+1) • (star (kernelCircle 1 θ))^n := by
    funext r
    rw [hk]
    simp only [Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal,mul_pow]
    push_cast
    ring
  rw [he,intervalIntegral.integral_smul_const,integral_pow,smul_smul]
  congr 1
  simp only [zero_pow (by omega : n+1+1≠0),sub_zero]
  push_cast
  ring

theorem monomial_integral_domain {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ,0<R θ) (n : ℕ) :
    IntegrableOn (fun y:Plane => (star y)^n) (RadialDomain.domain R) volume ∧
      (∫ y:Plane in RadialDomain.domain R, (star y)^n)=
        (1/(n+2):ℝ) • ∫ θ in -Real.pi..Real.pi, (R θ)^(n+2) • (star (kernelCircle 1 θ))^n := by
  have hG : Continuous (fun y:Plane => (star y)^n) := continuous_star.pow n
  refine ⟨RadialDomain.integrableOn_domain hR hG,?_⟩
  rw [RadialDomain.integral_domain_polar hR hpos hG]
  simp_rw [radial_monomial_integral]
  exact intervalIntegral.integral_smul _ _

theorem weighted_monomial_integral {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ,0<R θ) (n : ℕ) :
    (∫ y:Plane, RadialAreaCentroid.density R y • (star y)^n)=
      (1/(Real.pi*(n+2)):ℝ) • ∫ θ in -Real.pi..Real.pi, (R θ)^(n+2) • (star (kernelCircle 1 θ))^n := by
  have he : (fun y:Plane => RadialAreaCentroid.density R y • (star y)^n)=
      (RadialDomain.domain R).indicator (fun y:Plane => Real.pi⁻¹ • (star y)^n) := by
    funext y
    by_cases hy : y∈RadialDomain.domain R <;> simp only [RadialAreaCentroid.density,indicator,hy,↓reduceIte,zero_smul]
  rw [he,integral_indicator (RadialDomain.measurableSet_domain hR),integral_smul,
    (monomial_integral_domain hR hpos n).2,smul_smul]
  congr 1
  field_simp


theorem conjugate_circle_power (n : ℕ) (θ : ℝ) :
    (star (kernelCircle 1 θ))^n=fourier (-(n:ℤ)) (θ:𝕋) := by
  have hcircle : fourier 1 (θ:𝕋)=kernelCircle 1 θ := by
    rw [CircularLogFourier.fourier_coe_source]
    simp only [Int.cast_one,mul_one]
    rw [mul_comm Complex.I (θ:ℂ)]
    simp [Complex.exp_mul_I,kernelCircle]
  have hp (k : ℕ) : fourier (k:ℤ) (θ:𝕋)=(kernelCircle 1 θ)^k := by
    induction k with
    | zero => simp only [Nat.cast_zero,fourier_zero,pow_zero]
    | succ k ih => rw [Nat.cast_succ,fourier_add,ih,hcircle,pow_succ]
  rw [fourier_neg,hp]
  exact (star_pow _ _).symm

def angularPower (f : ℤ → ℂ) (n : ℕ) : C(𝕋,ℂ) :=
  ⟨fun x => (1+reconstruct f x)^(n+2),(continuous_const.add (reconstruct f).continuous).pow _⟩

def momentCoefficient (f : ℤ → ℂ) (n : ℕ) : ℂ :=
  (2/(n+2):ℝ) • fourierCoeff (angularPower f n) (n:ℤ)

theorem profile_monomial_integral {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m, f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1) (n : ℕ) :
    Integrable (fun y:Plane => RadialAreaCentroid.density (profile f) y • (star y)^n) volume ∧
      (∫ y:Plane, RadialAreaCentroid.density (profile f) y • (star y)^n)=momentCoefficient f n := by
  have hR := continuous_profile f
  have hpos := profile_positive hf hs
  refine ⟨integrable_weighted_monomial hR n,?_⟩
  have he (θ : ℝ) : (profile f θ)^(n+2) • (star (kernelCircle 1 θ))^n=
      fourier (-(n:ℤ)) (θ:𝕋)*angularPower f n (θ:𝕋) := by
    rw [conjugate_circle_power]
    simp only [angularPower,ContinuousMap.coe_mk,Complex.real_smul,Complex.ofReal_pow,profile_complex hf hr θ]
    ring
  rw [weighted_monomial_integral hR hpos n]
  simp_rw [he]
  rw [integral_character (angularPower f n) (n:ℤ),smul_smul]
  have hn : (n+2:ℝ)≠0 := by positivity
  have hscale : (1/(Real.pi*(n+2)):ℝ)*(2*Real.pi)=2/(n+2) := by
    field_simp [Real.pi_ne_zero,hn]
  rw [hscale]
  rfl

theorem chart_monomial_mean {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g) (n : ℕ) :
    let R := WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)
    Integrable (fun y:Plane => RadialAreaCentroid.density R y • (star y)^n) volume ∧
      (∫ y:Plane, RadialAreaCentroid.density R y)=1 ∧
      (∫ y:Plane, RadialAreaCentroid.density R y • (star y)^n)=
        momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) n := by
  dsimp only
  have hc := WienerAreaChart.coordinate_spec hρ g hg
  have hv : ‖WienerAreaChart.coordinate hρ g‖≤1/16 := by linarith only [hc.1,hg]
  have hf := WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hreal := WienerAreaChartGeometry.radial_reality hρ g hg hr
  have hsmall := WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g) hv
  have hmean := profile_monomial_integral hf hreal hsmall n
  exact ⟨hmean.1,(WienerAreaChartGeometry.unit_mass hρ g hg hgl hr).2,hmean.2⟩


theorem chart_moment_zero {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g) :
    momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) 0=1 := by
  have hm := chart_monomial_mean hρ g hg hgl hr 0
  calc
    _ = ∫ y:Plane, (RadialAreaCentroid.density
        (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y:ℂ) := by
      simpa only [pow_zero,Complex.real_smul,mul_one] using hm.2.2.symm
    _ = Complex.ofReal (∫ y:Plane, RadialAreaCentroid.density
        (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y) := integral_complex_ofReal
    _ = 1 := by rw [hm.2.1]; rfl

theorem chart_moment_one {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g) :
    momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) 1=0 := by
  have hm := chart_monomial_mean hρ g hg hgl hr 1
  have hc := WienerAreaChartGeometry.centered hρ g hg hgl hr
  have hi := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hc.1
  rw [hc.2,map_zero] at hi
  have hz : (∫ y:Plane, RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y • star y)=0 := by
    simpa only [map_smul,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,Complex.star_def] using! hi
  have he : momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) 1=
      ∫ y:Plane, RadialAreaCentroid.density
        (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y • star y := by
    simpa only [pow_one] using hm.2.2.symm
  exact he.trans hz

end EulerLean.Patch.RadialMonomialMean
