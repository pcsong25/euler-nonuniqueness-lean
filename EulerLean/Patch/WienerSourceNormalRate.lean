/-
An actual normal-rate coefficient vector for the SAME source area chart.
The exterior forcing is its genuine antiholomorphic Taylor/patch-mean
series. Its reconstruction, weighted summability and the canonical self
expansion construct the full rate, with the actual original circulation.
A compact C1 stream is derived from the supplied local divergence-free
field; its mean is identified with the literal patch mean. Genuine flux
cancellation then proves the low constraint differential for this actual
constructed vector. No stream, assigned normal representation, low-mode
tangency, contour evolution or patch-transport oracle is an input.
-/
import EulerLean.Patch.WienerNormalRateCoefficients

noncomputable section
namespace EulerLean.Patch.WienerSourceNormalRate
open Set Filter Metric MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerAreaChartGeometry WienerAreaChartRegularity FourierReconstruction FourierAngularDerivative
open FourierRadialConstraints WienerChartProfileConvergence WienerAreaTangentUniqueness
local notation "E" => Space ℤ

def forcing {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane→Plane) (b : Plane) (g : E) : ℤ→ℂ :=
  RadialExteriorSeries.forcingCoefficients (ExteriorTaylorCoefficients.normalizedCoefficient η V b)
    (radialCoefficients hρ g)
def array {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : Plane→Plane) (b : Plane) (g : E) : ℤ→ℂ :=
  WienerNormalRateCoefficients.coefficients ε (radialCoefficients hρ g) (forcing hρ η V b g)

theorem source_properties {ρ : ℝ} (hρ : 0≤ρ) (hρmax : ρ≤1/4)
    (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane→Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ) :
    Summable (fun m=>weight ρ 1 m*‖array hρ η ε V b g m‖) ∧
      (∀m,array hρ η ε V b g (-m)=star (array hρ η ε V b g m)) ∧
      ∀θ:ℝ,angular (array hρ η ε V b g) θ=((inner ℝ
        (RadialNormalProjection.normal (profile (radialCoefficients hρ g) θ)
          (deriv (profile (radialCoefficients hρ g)) θ) (kernelCircle 1 θ))
        (RadialCanonicalFlux.velocity ε (profile (radialCoefficients hρ g))
          (RadialDomain.contour (profile (radialCoefficients hρ g)) θ)+
          η • V (b+η • RadialDomain.contour (profile (radialCoefficients hρ g)) θ)-
          RadialExteriorOperator.mean η V b (radialCoefficients hρ g)):ℝ):ℂ) := by
  have hf2 := (radial_second_order hρ g hg hgl hg2).1
  have hf1 := radial_first_order hρ g hg
  have hr := radial_reality hρ g hg hgr
  have hF := (RadialExteriorSeries.actual_source_bound hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR).2.1
  have hval := RadialExteriorSeriesValue.chart_reconstruction hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR
  exact ⟨WienerNormalRateCoefficients.summable_coefficients hρ hf2 hf1.2.2 hF ε,
    WienerNormalRateCoefficients.reality ε _ _,
    WienerNormalRateCoefficients.actual_normal_value hρ hf2 hf1.2.2 hr hF η ε V b hval⟩

theorem exists_tangent_rate {ρ : ℝ} (hρ : 0≤ρ) (hρmax : ρ≤1/4)
    (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane→Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ) :
    ∃k:E,coefficients (weight ρ 1) k=array hρ η ε V b g ∧
      constraintDifferential hρ (radialState hρ g) k=0 := by
  have hF := source_properties hρ hρmax g hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR ε
  let k := ofCoefficients (weight_pos ρ 1) (array hρ η ε V b g) hF.1
  have hk : coefficients (weight ρ 1) k=array hρ η ε V b g := coefficients_ofCoefficients _ _ _
  let f := radialCoefficients hρ g
  have hf1 := radial_first_order hρ g hg
  have hfn := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1.1).1
  have hdf := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1.1).2
  have hsum : (∑' m,‖f m‖)<1 := by
    have hb := Summable.tsum_le_tsum (fun m=>le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ 1 m)) hfn hf1.1
    exact (hb.trans hf1.2.2).trans_lt (by norm_num)
  have hprof := contDiff_one_profile hfn hdf
  have hp := profile_positive hfn hsum
  have hlt := RadialSeriesMean.profile_lt_two hfn hsum
  obtain ⟨P,hP,_,hPeq⟩ := RadialExteriorStream.exists_core_stream hS hV hdiv hball hη hηR
  have hm := (RadialExteriorStream.actual_mean_eq (continuous_profile f) hlt hP hPeq).2
  change RadialCenteredStreamFlux.mean (profile f) P=RadialExteriorOperator.mean η V b f at hm
  refine ⟨k,hk,?_⟩
  refine RadialPhysicalFluxTangency.actual_low_tangency hρ (radialState hρ g) k
    (radial_reality hρ g hg hgr) (by simpa only [hk] using hF.2.1) hprof hp hP ε
    (unit_mass hρ g hg hgl hgr).2 ?_
  intro θ
  rw [hk,coefficients_radialState]
  have hy : ‖RadialDomain.contour (profile f) θ‖<2 := by
    rw [RadialDomain.contour,norm_smul,Real.norm_of_nonneg (hp θ).le]
    simpa only [norm_kernelCircle_eq_abs,abs_one,mul_one] using hlt θ
  rw [hPeq _ hy,hm]
  simpa only [Complex.ofReal_re] using congrArg Complex.re (hF.2.2 θ)

end EulerLean.Patch.WienerSourceNormalRate
