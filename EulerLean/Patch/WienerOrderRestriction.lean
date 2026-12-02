/-
Actual order-lowering operators on the SAME analytic radius. The models
are weighted lp1 coordinates, so this is a genuine positive weight-ratio
CLM, not an identity of weighted types. It is contractive, preserves the
physical coefficients and agrees with the actual finite radius lift after
one derivative gain. Its relation to radius-zero chart reweighting is
proved by coefficient injectivity. This supports transfer of the proved
stronger analytic margins to the SAME already selected Galerkin limit.
-/
import EulerLean.Patch.WienerGalerkinClosedGrowth

noncomputable section
namespace EulerLean.Patch.WienerOrderRestriction
open CircularMultiplier WeightedWienerSpace WienerFiniteRadiusLift
open WienerGalerkinLimitGeometry WienerRadiusRestriction
local notation "E" => Space ℤ

def operator (ρ : ℝ) (k : ℕ) : E →L[ℂ] E := WienerRadiusRestriction.operator
  (weight_pos ρ k) (weight_pos ρ (k+1)) (WienerNormalRemainder.order_step ρ k)

theorem physical_coefficients (ρ : ℝ) (k : ℕ) (g : E) :
    coefficients (weight ρ k) (operator ρ k g)=coefficients (weight ρ (k+1)) g :=
  coefficients_restrict (weight_pos ρ k) (weight_pos ρ (k+1)) (WienerNormalRemainder.order_step ρ k) g

theorem norm_operator_le (ρ : ℝ) (k : ℕ) : ‖operator ρ k‖≤1 :=
  WienerRadiusRestriction.norm_operator_le _ _ _

theorem norm_apply_le (ρ : ℝ) (k : ℕ) (g : E) : ‖operator ρ k g‖≤‖g‖ :=
  norm_restrict_le (weight_pos ρ k) (weight_pos ρ (k+1)) (WienerNormalRemainder.order_step ρ k) g

theorem radius_commute {ρ σ : ℝ} (hrs : ρ≤σ) (k : ℕ) (g : E) :
    radiusOperator hrs k (operator σ k g)=operator ρ k (radiusOperator hrs (k+1) g) := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ k)
  rw [physical_coefficients_radiusOperator,physical_coefficients,physical_coefficients,
    physical_coefficients_radiusOperator]

theorem gain_lift {ρ σ : ℝ} (hrs : ρ<σ) (N : ℕ) (g : E) :
    operator ρ 1 (WienerDerivativeGain.operator hrs 1 (lift σ N g))=lift ρ N g := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
  rw [physical_coefficients,WienerDerivativeGain.physical_coefficients_operator,coefficients_lift,coefficients_lift]

theorem toBase_eq_radius {ρ : ℝ} (hρ : 0≤ρ) (g : E) :
    toBase hρ g=radiusOperator hρ 1 (operator ρ 1 g) := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos 0 1)
  rw [WienerGalerkinLimitGeometry.physical_coefficients,physical_coefficients_radiusOperator,physical_coefficients]

end EulerLean.Patch.WienerOrderRestriction
