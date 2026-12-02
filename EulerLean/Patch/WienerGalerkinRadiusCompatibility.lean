/-
The actual finite coupled centroid/shape field has the SAME physical
coefficients under genuine analytic-radius restriction, source PDF86.
The finite projection commutes with restriction, and the already selected
physical radial graph agrees by proved chart uniqueness. Thus the literal
self coefficients, physical exterior Fourier integrals, and actual patch
mean all agree. No reassigned graph, coefficient/mean certificate,
coefficient evolution or cutoff-uniform lifespan is assumed.
-/
import EulerLean.Patch.WienerChartRadiusCompatibility
import EulerLean.Patch.WienerCoupledGalerkinBounds

noncomputable section
namespace EulerLean.Patch.WienerGalerkinRadiusCompatibility
open Set WeightedWienerSpace WeightedWienerAlgebra CircularMultiplier WienerFiniteHighBand
open WienerRadiusRestriction WienerChartRadiusCompatibility WienerCoupledGalerkin
local notation "E" => Space ℤ
variable {ρ σ : ℝ} (hρ : 0≤ρ) (hσ : 0≤σ) (hrs : ρ≤σ)

theorem projection_commute (N : ℕ) (g : E) :
    radiusOperator hrs 1 (projection N g)=projection N (radiusOperator hrs 1 g) := by
  rw [projection_apply,projection_apply]
  exact mask_commute hrs (band N:Set ℤ) g

theorem physical_projected_coefficients (N : ℕ) (g : E) :
    coefficients (weight ρ 1) (projection N (radiusOperator hrs 1 g))=
      coefficients (weight σ 1) (projection N g) := by
  rw [← projection_commute,physical_coefficients_radiusOperator]

theorem physical_graph (N : ℕ) (g : E) (hg : ‖g‖≤1/64) :
    graph hρ N (radiusOperator hrs 1 g)=graph hσ N g := by
  unfold graph
  rw [← projection_commute]
  exact physical_radial_coefficients hρ hσ hrs (projection N g) ((norm_projection_le N g).trans hg)

theorem physical_self_coefficients (ε : ℝ) (N : ℕ) (g : E) (hg : ‖g‖≤1/64) :
    WienerSelfGalerkin.selfCoefficients hρ ε N (radiusOperator hrs 1 g)=
      WienerSelfGalerkin.selfCoefficients hσ ε N g := by
  simp only [WienerSelfGalerkin.selfCoefficients,ChartAreaNormalRemainder.reducedCoefficients,
    ChartAreaNormalRemainder.fullCoefficients]
  rw [physical_projected_coefficients]
  have he := physical_graph hρ hσ hrs N g hg
  change WienerAreaChartGeometry.radialCoefficients hρ (projection N (radiusOperator hrs 1 g))=
    WienerAreaChartGeometry.radialCoefficients hσ (projection N g) at he
  rw [he]

theorem physical_exterior_coefficients (η : ℝ) (V : Plane → Plane) (N : ℕ) (b : Plane) (g : E)
    (hg : ‖g‖≤1/64) :
    exteriorCoefficients hρ η V N b (radiusOperator hrs 1 g)=exteriorCoefficients hσ η V N b g := by
  unfold exteriorCoefficients
  rw [physical_graph hρ hσ hrs N g hg]

theorem physical_shape_field (η ε : ℝ) (V : Plane → Plane) (N : ℕ) (b : Plane) (g : E)
    (hg : ‖g‖≤1/64) :
    coefficients (weight ρ 1) (shapeField hρ η ε V N b (radiusOperator hrs 1 g))=
      coefficients (weight σ 1) (shapeField hσ η ε V N b g) := by
  simp only [shapeField,WeightedWienerAlgebra.coefficients_add,WienerSelfGalerkin.coefficients_selfField,
    coefficients_exteriorField]
  rw [physical_self_coefficients hρ hσ hrs ε N g hg,physical_exterior_coefficients hρ hσ hrs η V N b g hg]

theorem shape_field_commute (η ε : ℝ) (V : Plane → Plane) (N : ℕ) (b : Plane) (g : E)
    (hg : ‖g‖≤1/64) :
    radiusOperator hrs 1 (shapeField hσ η ε V N b g)=
      shapeField hρ η ε V N b (radiusOperator hrs 1 g) := by
  apply coefficients_injective (weight_pos ρ 1)
  rw [physical_coefficients_radiusOperator,physical_shape_field hρ hσ hrs η ε V N b g hg]

theorem centroid_field_eq (η : ℝ) (V : ℝ → Plane → Plane) (N : ℕ) (ζ : ℝ)
    (b : Plane) (g : E) (hg : ‖g‖≤1/64) :
    η • RadialExteriorOperator.mean η (V (η^2*ζ)) b (graph hρ N (radiusOperator hrs 1 g))=
      η • RadialExteriorOperator.mean η (V (η^2*ζ)) b (graph hσ N g) := by
  rw [physical_graph hρ hσ hrs N g hg]

end EulerLean.Patch.WienerGalerkinRadiusCompatibility
