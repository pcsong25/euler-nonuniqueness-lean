/-
Actual center dependence of the SAME patch mean, source PDF85-86.
A genuine instantaneous spatial differential bound on a convex open
neighborhood supplies the pointwise field difference by the primary MVT.
Both literal weighted field rows are L1 by the actual local Taylor proof
BEFORE subtraction and integration. The SAME chart's proved probability
normalization then gives ||mean_U(b)-mean_U(c)||<=eta*A*||b-c||.
No centroid trajectory, mean derivative, prescribed field-Lipschitz bound,
or coupled vector-field regularity is assumed. Graph and time dependence
still require separate proofs before Galerkin ODE existence.
-/
import EulerLean.Patch.RadialExteriorOperator
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace EulerLean.Patch.RadialMeanCenterLipschitz
open Set MeasureTheory Metric Euler RadialExteriorOperator RadialMonomialMean RadialSeriesMean
open FourierRadialConstraints

theorem chart_mean_difference {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖mean η V b (WienerAreaChartGeometry.radialCoefficients hρ g)-
      mean η V c (WienerAreaChartGeometry.radialCoefficients hρ g)‖≤η*A*‖b-c‖ := by
  let f := WienerAreaChartGeometry.radialCoefficients hρ g
  let μ := RadialAreaCentroid.density (profile f)
  have hc := WienerAreaChart.coordinate_spec hρ g hg
  have hv : ‖WienerAreaChart.coordinate hρ g‖≤1/16 := by linarith only [hc.1,hg]
  have hf := WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hfr := WienerAreaChartGeometry.radial_reality hρ g hg hr
  have hs := WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g) hv
  have hb := RadialExteriorMean.profile_exterior_integral hf hfr hs hS hV hdiv hcurl hR hballb
    (fun x hx => hA x (hballb (sphere_subset_closedBall hx))) hη hηR
  have hd := RadialExteriorMean.profile_exterior_integral hf hfr hs hS hV hdiv hcurl hR hballc
    (fun x hx => hA x (hballc (sphere_subset_closedBall hx))) hη hηR
  have hm := WienerAreaChartGeometry.unit_mass hρ g hg hgl hr
  have hpoint (y : Plane) :
      ‖μ y • (η • V (b+η • y))-μ y • (η • V (c+η • y))‖≤μ y*(η*A*‖b-c‖) := by
    by_cases hy : y∈RadialDomain.domain (profile f)
    · have hn : ‖y‖<2 := hy.trans (profile_lt_two hf hs (Complex.arg y))
      have hp (d : Plane) (hBd : closedBall d R⊆S) : d+η • y∈S := by
        apply hBd
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
        nlinarith only [hn,hη,hηR]
      have hdiff := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hV x hx).differentiableAt (hS.mem_nhds hx)) hA (hp c hballc) (hp b hballb)
      have hdiff' : ‖V (b+η • y)-V (c+η • y)‖≤A*‖b-c‖ := by
        simpa only [add_sub_add_right_eq_sub] using hdiff
      rw [← smul_sub,← smul_sub,norm_smul,norm_smul,
        Real.norm_of_nonneg (density_nonneg (profile f) y),Real.norm_of_nonneg hη.le]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff' hη.le)
        (density_nonneg (profile f) y)).trans_eq (by ring)
    · simp only [μ,RadialAreaCentroid.density,indicator_of_notMem hy,zero_smul,sub_self,norm_zero,zero_mul,le_refl]
  have hmi : Integrable μ volume := hm.1
  have hi : Integrable (fun y:Plane => μ y • (η • V (b+η • y))-μ y • (η • V (c+η • y))) volume :=
    hb.1.sub hd.1
  change ‖(∫ y:Plane,μ y • (η • V (b+η • y)))-(∫ y:Plane,μ y • (η • V (c+η • y)))‖≤_
  have hsub := integral_sub hb.1 hd.1
  change (∫ y:Plane,μ y • (η • V (b+η • y))-μ y • (η • V (c+η • y)))=
    (∫ y:Plane,μ y • (η • V (b+η • y)))-(∫ y:Plane,μ y • (η • V (c+η • y))) at hsub
  rw [← hsub]
  calc
    _ ≤ ∫ y:Plane,‖μ y • (η • V (b+η • y))-μ y • (η • V (c+η • y))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y:Plane,μ y*(η*A*‖b-c‖) := integral_mono hi.norm (hmi.mul_const _) hpoint
    _ = _ := by rw [integral_mul_const,show (∫ y:Plane,μ y)=1 from hm.2,one_mul]

end EulerLean.Patch.RadialMeanCenterLipschitz
