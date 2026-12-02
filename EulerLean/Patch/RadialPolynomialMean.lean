/-
Actual finite antiholomorphic polynomial means, source PDF85.
Every weighted monomial is genuinely L1 before finite integral linearity.
The generic profile still defines a 1/pi-weighted INTEGRAL. Only the SAME
real area-chart patch is asserted to have mass one and hence an actual
probability mean. Its proved C0=1 and C1=0 remove the constant/linear
terms exactly. The physical pullback eta V(b+eta y) retains eta^(n+1).
No Taylor remainder, infinite series interchange, centroid trajectory,
mean feedback, exterior evolution or coupled Galerkin solution is assumed.
-/
import EulerLean.Patch.RadialMonomialMean

noncomputable section
namespace EulerLean.Patch.RadialPolynomialMean
open MeasureTheory RadialMonomialMean FourierRadialConstraints

def polynomial (s : Finset ℕ) (c : ℕ → ℂ) (y : Plane) : ℂ :=
  ∑ n ∈ s, c n * (star y)^n

def centeredPolynomial (s : Finset ℕ) (c : ℕ → ℂ) (b z : Plane) : ℂ :=
  polynomial s c (z-b)

theorem weighted_polynomial (s : Finset ℕ) (c : ℕ → ℂ) (a : ℝ) (y : Plane) :
    a • polynomial s c y=∑ n ∈ s, c n * (a • (star y)^n) := by
  simp only [polynomial,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Complex.real_smul]
  ring

theorem integrable_weighted_polynomial {R : ℝ → ℝ} (hR : Continuous R)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    Integrable (fun y:Plane => RadialAreaCentroid.density R y • polynomial s c y) volume := by
  simp_rw [weighted_polynomial]
  exact integrable_finsetSum s (fun n _ => (integrable_weighted_monomial hR n).const_mul (c n))

theorem profile_polynomial_integral {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m, f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    Integrable (fun y:Plane => RadialAreaCentroid.density (profile f) y • polynomial s c y) volume ∧
      (∫ y:Plane, RadialAreaCentroid.density (profile f) y • polynomial s c y)=
        ∑ n ∈ s, c n * momentCoefficient f n := by
  refine ⟨integrable_weighted_polynomial (continuous_profile f) s c,?_⟩
  have hi (n : ℕ) (_hn : n∈s) : Integrable
      (fun y:Plane => c n * (RadialAreaCentroid.density (profile f) y • (star y)^n)) volume :=
    ((profile_monomial_integral hf hr hs n).1).const_mul (c n)
  simp_rw [weighted_polynomial]
  rw [integral_finsetSum s hi]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul,(profile_monomial_integral hf hr hs n).2]

theorem chart_polynomial_mean {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    let R := WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)
    Integrable (fun y:Plane => RadialAreaCentroid.density R y • polynomial s c y) volume ∧
      (∫ y:Plane, RadialAreaCentroid.density R y)=1 ∧
      (∫ y:Plane, RadialAreaCentroid.density R y • polynomial s c y)=
        ∑ n ∈ s, c n * momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) n := by
  dsimp only
  have hm (n : ℕ) := chart_monomial_mean hρ g hg hgl hr n
  refine ⟨integrable_weighted_polynomial
    (WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous s c,(hm 0).2.1,?_⟩
  have hi (n : ℕ) (_hn : n∈s) : Integrable (fun y:Plane => c n *
      (RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y •
        (star y)^n)) volume := ((hm n).1).const_mul (c n)
  simp_rw [weighted_polynomial]
  rw [integral_finsetSum s hi]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul,(hm n).2.2]

theorem chart_range_mean {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g)
    (N : ℕ) (c : ℕ → ℂ) :
    (∫ y:Plane, RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y •
      polynomial (Finset.range (N+2)) c y)=c 0+
        ∑ n ∈ Finset.range N, c (n+2) *
          momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) (n+2) := by
  rw [(chart_polynomial_mean hρ g hg hgl hr (Finset.range (N+2)) c).2.2]
  rw [Nat.add_comm N 2,Finset.sum_range_add]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    chart_moment_zero hρ g hg hgl hr,chart_moment_one hρ g hg hgl hr,mul_one,mul_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.add_comm 2 n]

theorem scaled_centered_polynomial (s : Finset ℕ) (c : ℕ → ℂ) (η : ℝ) (b y : Plane) :
    η • centeredPolynomial s c b (b+η • y)=
      polynomial s (fun n => (η:ℂ)^(n+1)*c n) y := by
  simp only [centeredPolynomial,add_sub_cancel_left,polynomial,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal,mul_pow,pow_succ]
  ring

theorem chart_scaled_range_mean {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g)
    (N : ℕ) (c : ℕ → ℂ) (η : ℝ) (b : Plane) :
    let R := WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)
    Integrable (fun y:Plane => RadialAreaCentroid.density R y •
      (η • centeredPolynomial (Finset.range (N+2)) c b (b+η • y))) volume ∧
      (∫ y:Plane, RadialAreaCentroid.density R y •
        (η • centeredPolynomial (Finset.range (N+2)) c b (b+η • y)))=
        (η:ℂ)*c 0+∑ n ∈ Finset.range N, ((η:ℂ)^(n+3)*c (n+2)) *
          momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) (n+2) := by
  dsimp only
  simp_rw [scaled_centered_polynomial]
  refine ⟨(chart_polynomial_mean hρ g hg hgl hr (Finset.range (N+2))
    (fun n => (η:ℂ)^(n+1)*c n)).1,?_⟩
  simpa only [Nat.zero_add,pow_one,Nat.add_assoc,Nat.reduceAdd] using
    chart_range_mean hρ g hg hgl hr N (fun n => (η:ℂ)^(n+1)*c n)

end EulerLean.Patch.RadialPolynomialMean
