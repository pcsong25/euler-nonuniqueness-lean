/-
The actual source normal-rate vector has the literal physical area-rate
Fourier coefficients. Genuine coefficient/product sums precede its
reconstruction; the actual field formula identifies that continuous
reconstruction before Haar integrability and Fourier coefficient recovery.
The source-data wrapper derives both the constructed vector's actual low
tangency and every coefficient of its physical area differential.
No assigned area-rate array, PDE or time derivative is assumed. Matching
the high rate with the Galerkin time derivative is a subsequent step.
-/
import EulerLean.Patch.WienerSourceNormalRate

noncomputable section
namespace EulerLean.Patch.WienerPhysicalAreaRate
open Set MeasureTheory Euler WeightedWienerSpace WienerProjections WienerLowChart
open WienerAreaChartGeometry WienerAreaChartRegularity WienerChartProfileConvergence
open WienerAreaTangentUniqueness FourierReconstruction FourierReconstructionProduct
open FourierRadialConstraints FourierAngularDerivative WienerConvolution CircularMultiplier
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)
local notation "E" => Space ℤ

def physical (η ε : ℝ) (V : Plane→Plane) (b : Plane) (f : ℤ→ℂ) (θ : 𝕋) : ℝ :=
  RadialExteriorOperator.radius f θ*inner ℝ
    (RadialNormalProjection.normal (RadialExteriorOperator.radius f θ) (RadialExteriorOperator.slope f θ)
      (fourier 1 θ))
    (RadialCanonicalFlux.velocity ε (profile f) (RadialExteriorOperator.radius f θ • fourier 1 θ)+
      η • V (b+η • (RadialExteriorOperator.radius f θ • fourier 1 θ))-RadialExteriorOperator.mean η V b f)

theorem physical_coe {f : ℤ→ℂ} (hf : Summable (fun m=>‖f m‖))
    (hd : Summable (fun m:ℤ=>|(m:ℝ)| * ‖f m‖)) (η ε : ℝ) (V : Plane→Plane) (b : Plane) (θ : ℝ) :
    physical η ε V b f (θ:𝕋)=profile f θ*inner ℝ
      (RadialNormalProjection.normal (profile f θ) (deriv (profile f) θ) (kernelCircle 1 θ))
      (RadialCanonicalFlux.velocity ε (profile f) (RadialDomain.contour (profile f) θ)+
        η • V (b+η • RadialDomain.contour (profile f) θ)-RadialExteriorOperator.mean η V b f) := by
  rw [physical,RadialExteriorOperator.radius_coe,RadialExteriorOperator.slope_coe hf hd,
    ← kernelCircle_one_fourier]
  rfl

theorem area_reconstruction {ρ : ℝ} (hρ : 0≤ρ) (r k : E)
    (hr : ∀m,coefficients (weight ρ 1) r (-m)=star (coefficients (weight ρ 1) r m)) (θ : ℝ) :
    angular (coefficients (weight ρ 1) (areaDifferential hρ r k)) θ=
      (profile (coefficients (weight ρ 1) r) θ:ℂ)*angular (coefficients (weight ρ 1) k) θ := by
  have hf := WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hρ 1) r
  have hg := WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hρ 1) k
  have hC := (summable_norm_convolution hf hg).1
  change reconstruct (coefficients (weight ρ 1) (k+productOperator hρ 1 r k)) (θ:𝕋)=_
  rw [WeightedWienerAlgebra.coefficients_add,coefficients_productOperator,reconstruct_add hg hC,
    reconstruct_convolution hf hg,profile_complex hf hr]
  change angular (coefficients (weight ρ 1) k) θ+
    angular (coefficients (weight ρ 1) r) θ*angular (coefficients (weight ρ 1) k) θ=_
  dsimp only [angular]
  ring

theorem source_area_rate {ρ : ℝ} (hρ : 0≤ρ) (hρmax : ρ≤1/4)
    (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane→Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ) :
    ∃k:E,coefficients (weight ρ 1) k=WienerSourceNormalRate.array hρ η ε V b g ∧
      constraintDifferential hρ (radialState hρ g) k=0 ∧
      Integrable (fun θ:𝕋=>(physical η ε V b (radialCoefficients hρ g) θ:ℂ)) Haar ∧
      ∀m:ℤ,coefficients (weight ρ 1) (areaDifferential hρ (radialState hρ g) k) m=
        fourierCoeff (fun θ:𝕋=>(physical η ε V b (radialCoefficients hρ g) θ:ℂ)) m := by
  obtain ⟨k,hk,hTang⟩ := WienerSourceNormalRate.exists_tangent_rate hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR ε
  have hNorm := (WienerSourceNormalRate.source_properties hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR ε).2.2
  have hf := radial_first_order hρ g hg
  have hplain := CircularLogSeriesVelocity.summability_of_weighted hρ hf.1
  have hD := WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hρ 1)
    (areaDifferential hρ (radialState hρ g) k)
  have he : (reconstruct (coefficients (weight ρ 1) (areaDifferential hρ (radialState hρ g) k)):𝕋→ℂ)=
      (fun θ:𝕋=>(physical η ε V b (radialCoefficients hρ g) θ:ℂ)) := by
    funext θ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    change angular _ t=_
    calc
      _ = (profile (coefficients (weight ρ 1) (radialState hρ g)) t:ℂ)*
          angular (coefficients (weight ρ 1) k) t :=
        area_reconstruction hρ (radialState hρ g) k (radial_reality hρ g hg hgr) t
      _ = _ := by
        rw [hk,coefficients_radialState,hNorm,physical_coe hplain.1 hplain.2,Complex.ofReal_mul]
  refine ⟨k,hk,hTang,?_,?_⟩
  · rw [←he]
    exact integrable_reconstruct hD
  · intro m
    rw [←he,fourierCoeff_reconstruct hD]

end EulerLean.Patch.WienerPhysicalAreaRate
