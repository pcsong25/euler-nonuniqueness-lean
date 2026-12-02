/-
Actual exterior Fourier-coefficient convergence for the coupled centroid
and SAME selected shape, source PDF85-86. These coefficients are literal
normalized Haar integrals of the physical area-normal field. Genuine row
integrability is proved before subtraction. The actual center/graph
estimate gives a bound independent of the coefficient index; hence true
uniform center and chart-state convergence give uniform convergence of
ALL exterior coefficients. No assigned forcing array, average, nonlinear
Galerkin limit equation or time derivative of a limit is assumed.
-/
import EulerLean.Patch.WienerChartProfileConvergence

noncomputable section
namespace EulerLean.Patch.WienerExteriorCoefficientLimit
open Set Filter Metric MeasureTheory Euler WeightedWienerSpace WienerAreaChartGeometry
open RadialExteriorOperator
open scoped Topology
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle:Measure 𝕋)
local notation "E" => Space ℤ

def coefficient {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane) (b : Plane) (g : E) (m : ℤ) : ℂ :=
  fourierCoeff (fun θ:𝕋 => (areaNormal η V b (radialCoefficients hρ g) θ:ℂ)) m

theorem integrable_row {ρ : ℝ} (hρ : 0≤ρ) (g : E) (hg : ‖g‖≤1/64)
    {S : Set Plane} {V : Plane → Plane} (hV : ContinuousOn V S)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    Integrable (fun θ:𝕋 => (areaNormal η V b (radialCoefficients hρ g) θ:ℂ)) Haar := by
  have hv := WienerAreaChart.coordinate_spec hρ g hg
  exact integrable_areaNormal (WienerRadialChart.coefficient_summability hρ _)
    (WienerRadialChart.coefficient_sum_small hρ _ (by linarith only [hv.1,hg])) hV hball hη hηR

theorem coefficient_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgl : WienerProjections.low g=0) (hhl : WienerProjections.low h=0)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (m : ℤ) :
    ‖coefficient hρ η V b g m-coefficient hρ η V c h m‖≤192*A*(η*‖b-c‖+η^2*‖g-h‖) := by
  have hiG := integrable_row hρ g hg hV.continuousOn hballb hη hηR
  have hiH := integrable_row hρ h hh hV.continuousOn hballc hη hηR
  apply WienerExteriorGalerkinLipschitz.fourier_difference_bound hiG hiH
  intro θ
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact RadialNormalGraphLipschitz.chart_areaNormal_difference hρ g h hg hh hgl hhl hgr hhr
    hS hconv hV hdiv hcurl hR hballb hballc hA hη hηR θ

theorem uniform_coefficient {α ι : Type*} {l : Filter ι} {ρ : ℝ} (hρ : 0≤ρ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : α → Plane → Plane}
    (hV : ∀ a,DifferentiableOn ℝ (V a) S)
    (hdiv : ∀ a,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V a) x)=0)
    (hcurl : ∀ a,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V a) x)=0)
    {R A η : ℝ} (hR : 0<R) (hA0 : 0≤A) (hA : ∀ a,∀ x∈S,‖fderiv ℝ (V a) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    {F : ι → α → E} {z : α → E} {B : ι → α → Plane} {c : α → Plane}
    (hF : ∀ n a,‖F n a‖≤1/64 ∧ WienerProjections.low (F n a)=0 ∧ WienerReality.reality (F n a)=F n a)
    (hz : ∀ a,‖z a‖≤1/64 ∧ WienerProjections.low (z a)=0 ∧ WienerReality.reality (z a)=z a)
    (hB : ∀ n a,closedBall (B n a) R⊆S) (hc : ∀ a,closedBall (c a) R⊆S)
    (hchart : TendstoUniformly F z l) (hcenter : TendstoUniformly B c l) :
    TendstoUniformly (fun n (p:α×ℤ) => coefficient hρ η (V p.1) (B n p.1) (F n p.1) p.2)
      (fun p => coefficient hρ η (V p.1) (c p.1) (z p.1) p.2) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let D := 1+192*A*(η+η^2)
  have hD : 0<D := by dsimp only [D]; positivity
  let δ := ε/D
  have hδ : 0<δ := div_pos hε hD
  filter_upwards [Metric.tendstoUniformly_iff.mp hchart δ hδ,
    Metric.tendstoUniformly_iff.mp hcenter δ hδ] with n hn hbn
  intro p
  have hg : ‖z p.1-F n p.1‖<δ := by simpa only [dist_eq_norm] using hn p.1
  have hb : ‖c p.1-B n p.1‖<δ := by simpa only [dist_eq_norm] using hbn p.1
  have he := coefficient_difference hρ (z p.1) (F n p.1) (hz p.1).1 (hF n p.1).1
    (hz p.1).2.1 (hF n p.1).2.1 (hz p.1).2.2 (hF n p.1).2.2
    hS hconv (hV p.1) (hdiv p.1) (hcurl p.1) hR (hc p.1) (hB n p.1) (hA p.1) hη hηR p.2
  have hbound := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb.le hη.le)
      (mul_le_mul_of_nonneg_left hg.le (sq_nonneg η))) (by positivity : 0≤192*A)
  have hEq : D*δ=ε := by dsimp only [δ]; exact mul_div_cancel₀ ε hD.ne'
  have hlast : 192*A*(η*δ+η^2*δ)<ε := by dsimp only [D] at hEq; nlinarith only [hEq,hδ]
  rw [dist_eq_norm]
  exact (he.trans hbound).trans_lt hlast

theorem uniform_mean {α ι : Type*} {l : Filter ι} {ρ : ℝ} (hρ : 0≤ρ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : α → Plane → Plane}
    (hV : ∀ a,DifferentiableOn ℝ (V a) S)
    (hdiv : ∀ a,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V a) x)=0)
    (hcurl : ∀ a,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V a) x)=0)
    {R A η : ℝ} (hR : 0<R) (hA0 : 0≤A) (hA : ∀ a,∀ x∈S,‖fderiv ℝ (V a) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    {F : ι → α → E} {z : α → E} {B : ι → α → Plane} {c : α → Plane}
    (hF : ∀ n a,‖F n a‖≤1/64 ∧ WienerProjections.low (F n a)=0 ∧ WienerReality.reality (F n a)=F n a)
    (hz : ∀ a,‖z a‖≤1/64 ∧ WienerProjections.low (z a)=0 ∧ WienerReality.reality (z a)=z a)
    (hB : ∀ n a,closedBall (B n a) R⊆S) (hc : ∀ a,closedBall (c a) R⊆S)
    (hchart : TendstoUniformly F z l) (hcenter : TendstoUniformly B c l) :
    TendstoUniformly (fun n a => mean η (V a) (B n a) (radialCoefficients hρ (F n a)))
      (fun a => mean η (V a) (c a) (radialCoefficients hρ (z a))) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let D := 1+η*A+48*A*η^2
  have hD : 0<D := by dsimp only [D]; positivity
  let δ := ε/D
  have hδ : 0<δ := div_pos hε hD
  filter_upwards [Metric.tendstoUniformly_iff.mp hchart δ hδ,
    Metric.tendstoUniformly_iff.mp hcenter δ hδ] with n hn hbn
  intro a
  have hg : ‖z a-F n a‖<δ := by simpa only [dist_eq_norm] using hn a
  have hb : ‖c a-B n a‖<δ := by simpa only [dist_eq_norm] using hbn a
  have he := RadialMeanGraphLipschitz.chart_joint_difference hρ (z a) (F n a) (hz a).1 (hF n a).1
    (hz a).2.1 (hF n a).2.1 (hz a).2.2 (hF n a).2.2
    hS hconv (hV a) (hdiv a) (hcurl a) hR (hc a) (hB n a) (hA a) hη hηR
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hb.le (by positivity : 0≤η*A))
    (mul_le_mul_of_nonneg_left hg.le (by positivity : 0≤48*A*η^2))
  have hEq : D*δ=ε := by dsimp only [δ]; exact mul_div_cancel₀ ε hD.ne'
  have hlast : η*A*δ+48*A*η^2*δ<ε := by dsimp only [D] at hEq; nlinarith only [hEq,hδ]
  rw [dist_eq_norm]
  exact (he.trans hbound).trans_lt hlast

end EulerLean.Patch.WienerExteriorCoefficientLimit
