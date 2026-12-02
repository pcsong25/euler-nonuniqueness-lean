/-
Actual centered exterior velocity bounds, source PDF82/85-86.
The constant field eta*V(b) is subtracted INSIDE genuine weighted L1
integrals. The SAME real chart's actual unit mass makes this cancellation
exact. Primary MVT on the provided convex local field region then gives
mean/center and boundary/center bounds2*A*eta^2, and hence the actual
de-rotated boundary-minus-mean bound4*A*eta^2. The circle phase has norm1
and multiplies BOTH field and mean. No field amplitude, mean bound, operator
Lipschitz estimate, centroid orbit or Galerkin solution is assumed.
-/
import EulerLean.Patch.RadialMeanGraphLipschitz

noncomputable section
namespace EulerLean.Patch.RadialCenteredExteriorBound
open Set MeasureTheory Metric Euler RadialExteriorOperator RadialMonomialMean RadialSeriesMean
open FourierRadialConstraints
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

theorem chart_bounds {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : WienerProjections.low g=0) (hr : WienerReality.reality g=g)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    let f := WienerAreaChartGeometry.radialCoefficients hρ g
    ‖mean η V b f-η • V b‖≤2*A*η^2 ∧
      (∀ θ:𝕋,‖η • V (boundary η b f θ)-η • V b‖≤2*A*η^2) ∧
      ∀ θ:𝕋,‖deRotated η V b f θ‖≤4*A*η^2 := by
  dsimp only
  let f := WienerAreaChartGeometry.radialCoefficients hρ g
  let μ := RadialAreaCentroid.density (profile f)
  have hc := WienerAreaChart.coordinate_spec hρ g hg
  have hv : ‖WienerAreaChart.coordinate hρ g‖≤1/16 := by linarith only [hc.1,hg]
  have hf : Summable (fun m => ‖f m‖) :=
    WienerRadialChart.coefficient_summability hρ (WienerAreaChart.coordinate hρ g)
  have hfr := WienerAreaChartGeometry.radial_reality hρ g hg hr
  have hs : (∑' m,‖f m‖)<1 :=
    WienerRadialChart.coefficient_sum_small hρ (WienerAreaChart.coordinate hρ g) hv
  have hfield := RadialExteriorMean.profile_exterior_integral hf hfr hs hS hV hdiv hcurl hR hball
    (fun x hx => hA x (hball (sphere_subset_closedBall hx))) hη hηR
  have hm := WienerAreaChartGeometry.unit_mass hρ g hg hgl hr
  have hb : b∈S := hball (mem_closedBall_self hR.le)
  have hA0 : 0≤A := (norm_nonneg (fderiv ℝ V b)).trans (hA b hb)
  have hpoint (y : Plane) (hy : ‖y‖≤2) : ‖η • V (b+η • y)-η • V b‖≤2*A*η^2 := by
    have hp : b+η • y∈S := by
      apply hball
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
      nlinarith only [hy,hη,hηR]
    have hd := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hV x hx).differentiableAt (hS.mem_nhds hx)) hA hb hp
    simp only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le] at hd
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hη.le]
    have hn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hA0) hη.le
    have hh := mul_le_mul_of_nonneg_left hd hη.le
    nlinarith only [hn,hh,hη]
  have hiB : Integrable (fun y:Plane => μ y • (η • V (b+η • y))) volume := hfield.1
  have hiC : Integrable (fun y:Plane => μ y • (η • V b)) volume := hm.1.smul_const _
  have hweighted (y : Plane) : ‖μ y • (η • V (b+η • y))-μ y • (η • V b)‖≤μ y*(2*A*η^2) := by
    by_cases hy : y∈RadialDomain.domain (profile f)
    · rw [← smul_sub,norm_smul,Real.norm_of_nonneg (density_nonneg (profile f) y)]
      exact mul_le_mul_of_nonneg_left (hpoint y (hy.le.trans (profile_lt_two hf hs (Complex.arg y)).le))
        (density_nonneg (profile f) y)
    · simp only [μ,RadialAreaCentroid.density,indicator_of_notMem hy,zero_smul,sub_self,norm_zero,zero_mul,le_refl]
  have hmean : ‖mean η V b f-η • V b‖≤2*A*η^2 := by
    have hconst : (∫ y:Plane,μ y • (η • V b))=η • V b := by
      rw [integral_smul_const,show (∫ y:Plane,μ y)=1 from hm.2,one_smul]
    change ‖(∫ y:Plane,μ y • (η • V (b+η • y)))-η • V b‖≤_
    rw [← hconst,← integral_sub hiB hiC]
    calc
      _ ≤ ∫ y:Plane,‖μ y • (η • V (b+η • y))-μ y • (η • V b)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y:Plane,μ y*(2*A*η^2) := integral_mono (hiB.sub hiC).norm (hm.1.mul_const _) hweighted
      _ = _ := by rw [integral_mul_const,show (∫ y:Plane,μ y)=1 from hm.2,one_mul]
  have hboundary (θ : 𝕋) : ‖η • V (boundary η b f θ)-η • V b‖≤2*A*η^2 := by
    have hn : ‖radius f θ • fourier 1 θ‖≤2 := by
      have hpos : 0≤radius f θ := (radius_bounds hf hs θ).1.le
      rw [norm_smul,Real.norm_of_nonneg hpos]
      simpa only [fourier_apply,Circle.norm_coe,mul_one] using (radius_bounds hf hs θ).2.le
    exact hpoint _ hn
  refine ⟨hmean,hboundary,?_⟩
  intro θ
  change ‖fourier (-1) θ*(η • V (boundary η b f θ)-mean η V b f)‖≤_
  rw [norm_mul]
  simp only [fourier_apply,Circle.norm_coe,one_mul]
  have hn := norm_sub_le_norm_sub_add_norm_sub (η • V (boundary η b f θ)) (η • V b) (mean η V b f)
  rw [norm_sub_rev (η • V b)] at hn
  exact hn.trans ((add_le_add (hboundary θ) hmean).trans_eq (by ring))

end EulerLean.Patch.RadialCenteredExteriorBound
