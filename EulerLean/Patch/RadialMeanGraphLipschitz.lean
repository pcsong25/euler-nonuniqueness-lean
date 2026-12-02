/-
Actual graph dependence of the SAME centroid mean, source PDF85-86.
Both genuine local exterior integrals equal their proved absolutely
convergent Taylor-moment series. The identical constant cancels, and
centering removes the linear term. Actual Cn differences and the original
Cauchy weighted coefficient sum give48*A*eta^2*||g-h||. Norm summability
of the difference is proved BEFORE the infinite triangle comparison.
No supplied mean/graph derivative or local-Lipschitz field oracle occurs.
The coupled boundary operator's full joint regularity remains separate.
-/
import EulerLean.Patch.RadialMomentDifference

noncomputable section
namespace EulerLean.Patch.RadialMeanGraphLipschitz
open Set MeasureTheory Metric Euler RadialExteriorOperator RadialMonomialMean ExteriorTaylorCoefficients

theorem chart_mean_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgl : WienerProjections.low g=0) (hhl : WienerProjections.low h=0)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖mean η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      mean η V b (WienerAreaChartGeometry.radialCoefficients hρ h)‖≤48*A*η^2*‖g-h‖ := by
  have hmg := RadialExteriorMean.chart_exterior_mean hρ g hg hgl hgr hS hV hdiv hcurl hR hball hA hη hηR
  have hmh := RadialExteriorMean.chart_exterior_mean hρ h hh hhl hhr hS hV hdiv hcurl hR hball hA hη hηR
  let E : ℕ → ℝ := fun n => (2:ℝ)^(n+1)*‖normalizedCoefficient η V b (n+1)‖
  have hE := normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR
  have hEs : Summable E := hE.1
  have htail : Summable (fun n => E (n+1)) := (summable_nat_add_iff 1).mpr hEs
  have htail_le : (∑' n,E (n+1))≤∑' n,E n := by
    have he := hEs.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at he
    have hz : 0≤E 0 := by dsimp only [E]; positivity
    linarith only [he,hz]
  let F : ℕ → ℂ := fun n => normalizedCoefficient η V b (n+2)*
    momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) (n+2)
  let G : ℕ → ℂ := fun n => normalizedCoefficient η V b (n+2)*
    momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ h) (n+2)
  have hF : Summable F := hmg.2.2.1.of_norm
  have hG : Summable G := hmh.2.2.1.of_norm
  have hpoint (n : ℕ) : ‖F n-G n‖≤(12*‖g-h‖)*E (n+1) := by
    simp only [F,G,← mul_sub,norm_mul]
    have hb := mul_le_mul_of_nonneg_left
      (RadialMomentDifference.chart_moment_difference hρ g h hg hh hgr hhr (n+2))
      (norm_nonneg (normalizedCoefficient η V b (n+2)))
    exact hb.trans_eq (by
      dsimp only [E]
      simp only [Nat.add_assoc,Nat.reduceAdd]
      ring)
  have hnorm : Summable (fun n => ‖F n-G n‖) :=
    (htail.mul_left (12*‖g-h‖)).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  change ‖(∫ y:Plane,RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y •
    (η • V (b+η • y)))-(∫ y:Plane,RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h)) y •
      (η • V (b+η • y)))‖≤_
  rw [hmg.2.2.2,hmh.2.2.2,add_sub_add_left_eq_sub]
  change ‖(∑' n,F n)-(∑' n,G n)‖≤_
  rw [← hF.tsum_sub hG]
  calc
    _ ≤ ∑' n,‖F n-G n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n,(12*‖g-h‖)*E (n+1) := Summable.tsum_le_tsum hpoint hnorm (htail.mul_left _)
    _ = (12*‖g-h‖)*(∑' n,E (n+1)) := htail.tsum_mul_left _
    _ ≤ (12*‖g-h‖)*(∑' n,E n) := mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ ≤ (12*‖g-h‖)*(4*A*η^2) := mul_le_mul_of_nonneg_left hE.2 (by positivity)
    _ = _ := by ring

theorem chart_joint_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgl : WienerProjections.low g=0) (hhl : WienerProjections.low h=0)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖mean η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      mean η V c (WienerAreaChartGeometry.radialCoefficients hρ h)‖≤
        η*A*‖b-c‖+48*A*η^2*‖g-h‖ := by
  have hcenter := RadialMeanCenterLipschitz.chart_mean_difference hρ g hg hgl hgr
    hS hconv hV hdiv hcurl hR hballb hballc hA hη hηR
  have hgraph := chart_mean_difference hρ g h hg hh hgl hhl hgr hhr hS hV hdiv hcurl hR hballc
    (fun x hx => hA x (hballc (sphere_subset_closedBall hx))) hη hηR
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (mean η V c (WienerAreaChartGeometry.radialCoefficients hρ g)) _).trans (add_le_add hcenter hgraph)

end EulerLean.Patch.RadialMeanGraphLipschitz
