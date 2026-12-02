import EulerLean.Vortex.PhaseCovariance

/-! Source17--19,43--44: the existing actual HALF third-derivative
contraction sends a full tensor error to an operator error at the SAME
nonzero displacement. No symmetry, trace-free, phase or PDE premise.
This does not identify an actual selected stage or estimate its impulse. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ThirdContractionTensorStabilityHelper
open KernelGradient RemoteGradient ReceiverCoefficient

private theorem contraction_sub {x : Plane} (hx : x ≠ 0)
    (S T : Plane →L[ℝ] Plane) :
    thirdContraction x (S - T) = thirdContraction x S - thirdContraction x T := by
  rw [thirdContraction_eq_antiLinear hx, thirdContraction_eq_antiLinear hx,
    thirdContraction_eq_antiLinear hx, ← antiLinear_sub]
  congr 1
  simp only [sub_apply, star_add, star_sub, star_mul]
  ring

private theorem contraction_norm {x : Plane} (hx : x ≠ 0)
    (T : Plane →L[ℝ] Plane) :
    ‖thirdContraction x T‖ = (‖x‖⁻¹)^4 * ‖B T‖ := by
  rw [thirdContraction_eq_antiLinear hx, B_eq_antiLinear, norm_antiLinear,
    norm_antiLinear, norm_mul, norm_pow, norm_inv, norm_star]

theorem norm_difference_le {x : Plane} (hx : x ≠ 0)
    (S T : Plane →L[ℝ] Plane) :
    ‖thirdContraction x S - thirdContraction x T‖ ≤ 6 * ‖S - T‖ / ‖x‖^4 := by
  rw [← contraction_sub hx, contraction_norm hx]
  calc
    _ ≤ (‖x‖⁻¹)^4 * (6 * ‖S - T‖) :=
      mul_le_mul_of_nonneg_left (norm_B_le (S - T)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

end EulerLean.Vortex.ThirdContractionTensorStabilityHelper
