/-
Genuine infinite exterior-normal coefficient series, source PDF85.
The actual monomial arrays have growth (n+2)*(3/2)^n, strictly below the
physical Cauchy weight2^n. Primary geometric sums prove an explicit500
majorant. A genuine weighted Banach series constructs the literal row tsums,
with weighted/output summability and absolute summability of EVERY row proved
before the norm comparison. The SAME chart gives the bound
500*EU*(1+||g||_2), with only first-order smallness.
The coefficients are not assigned forcing values. Identification with an
actual arbitrary exterior field uses its genuine Taylor series and remains
a separate step; no contour evolution or cutoff-uniform lifetime is claimed.
-/
import EulerLean.Patch.RadialExteriorMonomialBounds

noncomputable section
namespace EulerLean.Patch.RadialExteriorSeries
open Set Filter CircularMultiplier WienerLogSeries WienerProjections
open RadialExteriorMonomial RadialExteriorMonomialBounds

def geometricWeight (n : ℕ) : ℝ := 25*((n:ℝ)+2)*(3/4:ℝ)^n
def forcingCoefficients (c : ℕ → ℂ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑' n:ℕ,normalCoefficients (c (n+1)) f (n+1) m

theorem geometricWeight_nonneg (n : ℕ) : 0≤geometricWeight n := by unfold geometricWeight; positivity

theorem geometricWeight_summable : Summable geometricWeight := by
  have hr : ‖(3/4:ℝ)‖<1 := by norm_num
  have hn : Summable (fun n:ℕ => (n:ℝ)*(3/4:ℝ)^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hg := summable_geometric_of_norm_lt_one hr
  convert! (hn.add (hg.mul_left 2)).mul_left 25 using 1
  funext n
  dsimp only [geometricWeight]
  ring

theorem geometricWeight_sum : (∑' n,geometricWeight n)=500 := by
  have hr : ‖(3/4:ℝ)‖<1 := by norm_num
  have hn : Summable (fun n:ℕ => (n:ℝ)*(3/4:ℝ)^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hg := summable_geometric_of_norm_lt_one hr
  have he : geometricWeight=fun n:ℕ =>25*((n:ℝ)*(3/4:ℝ)^n+2*(3/4:ℝ)^n) := by
    funext n
    dsimp only [geometricWeight]
    ring
  rw [he,tsum_mul_left,hn.tsum_add (hg.mul_left 2),hg.tsum_mul_left,
    tsum_coe_mul_geometric_of_norm_lt_one hr,tsum_geometric_of_norm_lt_one hr]
  norm_num

theorem geometricWeight_le (n : ℕ) : geometricWeight n≤500 := by
  rw [← geometricWeight_sum]
  exact geometricWeight_summable.le_tsum n (fun m _ => geometricWeight_nonneg m)

theorem monomial_majorant (n : ℕ) (c : ℂ) (D : ℝ) :
    25*((n:ℝ)+2)*(3/2:ℝ)^n*‖c‖*(1+D)=geometricWeight n*((2:ℝ)^n*‖c‖)*(1+D) := by
  have hp : (3/2:ℝ)^n=(3/4:ℝ)^n*(2:ℝ)^n := by rw [← mul_pow]; norm_num
  rw [hp]
  dsimp only [geometricWeight]
  ring

theorem chart_series_bound {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4)
    (g : WeightedWienerSpace.Space ℤ) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m => weight ρ 2 m*‖WeightedWienerSpace.coefficients (weight ρ 1) g m‖))
    (c : ℕ → ℂ) (hc : Summable (fun n => (2:ℝ)^(n+1)*‖c (n+1)‖)) :
    let f := WienerAreaChartGeometry.radialCoefficients hρ0 g
    (∀ m, Summable (fun n => ‖normalCoefficients (c (n+1)) f (n+1) m‖)) ∧
      Summable (fun m => weight ρ 1 m*‖forcingCoefficients c f m‖) ∧
      wienerNorm ρ 1 (forcingCoefficients c f)≤500*(∑' n,(2:ℝ)^(n+1)*‖c (n+1)‖)*
        (1+wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)) := by
  dsimp only
  let f := WienerAreaChartGeometry.radialCoefficients hρ0 g
  let D := wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)
  let F (n : ℕ) : ℤ → ℂ := normalCoefficients (c (n+1)) f (n+1)
  let b (n : ℕ) : ℝ := (500*(1+D))*((2:ℝ)^(n+1)*‖c (n+1)‖)
  have hD : 0≤D := wienerNorm_nonneg _ _ _
  have hF (n : ℕ) := chart_normal_bound hρ0 hρ g hg hgl hgr hg2 (c (n+1)) (n+1)
  have hb : Summable b := hc.mul_left _
  have hbound (n : ℕ) : wienerNorm ρ 1 (F n)≤b n := by
    have he := monomial_majorant (n+1) (c (n+1)) D
    have hscale := mul_le_mul_of_nonneg_right (geometricWeight_le (n+1))
      (by positivity : 0≤((2:ℝ)^(n+1)*‖c (n+1)‖)*(1+D))
    apply (hF n).2.trans
    rw [he]
    calc
      _ = geometricWeight (n+1)*(((2:ℝ)^(n+1)*‖c (n+1)‖)*(1+D)) := by ring
      _ ≤ 500*(((2:ℝ)^(n+1)*‖c (n+1)‖)*(1+D)) := hscale
      _ = _ := by dsimp only [b]; ring
  have hnorm : Summable (fun n => wienerNorm ρ 1 (F n)) :=
    hb.of_nonneg_of_le (fun n => wienerNorm_nonneg _ _ _) hbound
  have hrows (m : ℤ) : Summable (fun n => ‖F n m‖) := by
    apply hnorm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    have hw := (hF n).1.le_tsum m (fun j _ => mul_nonneg (weight_pos ρ 1 j).le (norm_nonneg _))
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ0 1 m)).trans hw
  obtain ⟨G,hG,hGn,hGe⟩ := coefficient_series (weight ρ 1) (weight_pos ρ 1) F (fun n => (hF n).1) b hb hbound
  have heq : G=forcingCoefficients c f := funext (fun m => (hGe m).2)
  rw [heq] at hG hGn
  refine ⟨hrows,hG,?_⟩
  change wienerNorm ρ 1 (forcingCoefficients c f)≤∑' n,b n at hGn
  have he : (∑' n,b n)=(500*(1+D))*(∑' n,(2:ℝ)^(n+1)*‖c (n+1)‖) := hc.tsum_mul_left _
  exact hGn.trans_eq (he.trans (by ring))

theorem actual_source_bound {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4)
    (g : WeightedWienerSpace.Space ℤ) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m => weight ρ 2 m*‖WeightedWienerSpace.coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,Euler.PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀ x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    let c := ExteriorTaylorCoefficients.normalizedCoefficient η V b
    let f := WienerAreaChartGeometry.radialCoefficients hρ0 g
    (∀ m, Summable (fun n => ‖normalCoefficients (c (n+1)) f (n+1) m‖)) ∧
      Summable (fun m => weight ρ 1 m*‖forcingCoefficients c f m‖) ∧
      wienerNorm ρ 1 (forcingCoefficients c f)≤2000*A*η^2*
        (1+wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)) := by
  dsimp only
  have hC := ExteriorTaylorCoefficients.normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR
  have hs := chart_series_bound hρ0 hρ g hg hgl hgr hg2 _ hC.1
  have hD := wienerNorm_nonneg ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)
  refine ⟨hs.1,hs.2.1,?_⟩
  exact hs.2.2.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC.2 (by norm_num : (0:ℝ)≤500)) (by positivity)).trans_eq (by ring))

end EulerLean.Patch.RadialExteriorSeries
