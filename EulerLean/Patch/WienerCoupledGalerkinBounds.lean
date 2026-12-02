/-
Cutoff-independent instantaneous bounds for the actual coupled Galerkin
field, source PDF85-86. The exterior coefficients are genuine Fourier
integrals of the physical normal field. Its actual Taylor reconstruction
and the contractive finite projection give a bound independent of N.
The imaginary linear self spectrum is separated exactly before bounding
the nonlinear/forcing coefficient residual. The W2 norm here is that of
the SAME projected physical coefficients, not an assumed higher bound.
No time-energy derivative, uniform lifespan or contour solution is claimed.
-/
import EulerLean.Patch.RadialExteriorSeriesValue

noncomputable section
namespace EulerLean.Patch.WienerCoupledGalerkinBounds
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerNormalRemainder WienerLogDifference RadialNormalRemainder
open RadialExteriorMonomialBounds
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "E" => Space ℤ

theorem exterior_bound {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4) (N : ℕ) (g : E)
    (hg : ‖g‖≤1/64) (hgr : WienerReality.reality g=g)
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀ x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖exteriorField hρ0 η V N b g‖≤2000*A*η^2*
      (1+wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g))) := by
  have hPg := (norm_projection_le N g).trans hg
  have hPr : WienerReality.reality (projection N g)=projection N g := by rw [projection_reflection,hgr]
  have hG := projection_gain ρ N g
  have hs := RadialExteriorSeries.actual_source_bound hρ0 hρ (projection N g) hPg
    (projection_low N g) hPr hG.1 hS hV hdiv hcurl hR hball hA hη hηR
  have he := funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ (projection N g) hPg
    (projection_low N g) hPr hG.1 hS hV hdiv hcurl hR hball hA hη hηR)
  rw [norm_eq_wienerNorm ρ 1,coefficients_exteriorField,exteriorCoefficients]
  change wienerNorm ρ 1 (truncate N (fourierCoeff (fun θ:AddCircle (2*Real.pi) =>
    (RadialExteriorOperator.areaNormal η V b (WienerAreaChartGeometry.radialCoefficients hρ0 (projection N g)) θ:ℂ))))≤_
  rw [he]
  exact (truncate_weighted ρ 1 N hs.2.1).trans hs.2.2


theorem truncate_add (N : ℕ) (F G : ℤ → ℂ) :
    truncate N (F+G)=truncate N F+truncate N G := by
  funext m
  by_cases hm : m∈band N <;> simp [truncate,hm]

theorem truncate_diagonal_projection (ρ ε : ℝ) (N : ℕ) (g : E) :
    truncate N (diagonal ε (coefficients (weight ρ 1) (projection N g)))=
      diagonal ε (coefficients (weight ρ 1) (projection N g)) := by
  funext m
  by_cases hm : m∈band N
  · simp only [truncate,indicator_of_mem hm]
  · have hz : coefficients (weight ρ 1) (projection N g) m=0 := by
      rw [coefficients_projection]
      simp [truncate,hm]
    simp only [truncate,indicator_of_notMem hm,CircularMultiplier.diagonal,hz,mul_zero]

theorem residual_eq {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : E) :
    coefficients (weight ρ 1) (shapeField hρ η ε V N b g)-
      diagonal ε (coefficients (weight ρ 1) (projection N g))=
      truncate N (ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N g))+
        exteriorCoefficients hρ η V N b g := by
  rw [shapeField,WeightedWienerAlgebra.coefficients_add,WienerSelfGalerkin.coefficients_selfField,
    coefficients_exteriorField,WienerSelfGalerkin.selfCoefficients,truncate_add,truncate_diagonal_projection]
  funext m
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

theorem nonlinear_forcing_bound {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4) (N : ℕ) (g : E)
    (hg : ‖g‖≤1/64) (hgr : WienerReality.reality g=g) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀ x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    let F := coefficients (weight ρ 1) (shapeField hρ0 η ε V N b g)-
      diagonal ε (coefficients (weight ρ 1) (projection N g))
    Summable (fun m => weight ρ 1 m*‖F m‖) ∧
      wienerNorm ρ 1 F≤
        2048* |ε| *phase ρ^2*‖projection N g‖*
          wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g))+
        2000*A*η^2*(1+wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g))) := by
  dsimp only
  rw [residual_eq]
  have hPg := (norm_projection_le N g).trans hg
  have hN := ChartAreaNormalRemainder.reduced_bound hρ0 ε (projection N g) hPg
    (projection_low N g) (projection_gain ρ N g).1
  have hNt := truncate_weighted ρ 1 N hN.1
  have hE := exterior_bound hρ0 hρ N g hg hgr hS hV hdiv hcurl hR hball hA hη hηR
  rw [norm_eq_wienerNorm ρ 1,coefficients_exteriorField] at hE
  have hsum := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le)
    (truncate N (ChartAreaNormalRemainder.reducedCoefficients hρ0 ε (projection N g)))
    (exteriorCoefficients hρ0 η V N b g)
    (truncate_summable ρ 1 N (ChartAreaNormalRemainder.reducedCoefficients hρ0 ε (projection N g)))
    (exterior_summable hρ0 η V N 1 b g)
  exact ⟨hsum.1,hsum.2.trans (add_le_add (hNt.trans hN.2) hE)⟩

end EulerLean.Patch.WienerCoupledGalerkinBounds
