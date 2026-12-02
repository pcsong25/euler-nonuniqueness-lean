import EulerLean.Patch.CenteredRotatingDensity
import EulerLean.Vortex.RotationNormalization

/-!
# Canonical velocity of the actual centered, rotated density

Source: the moving coordinates on PDF pp.78--79. The density is the
literal pullback by translation and physical rotation. Both singular
kernel rows are genuinely integrable before the measure-preserving
change of variables and the continuous-linear-map integral identity.
Kernel covariance includes the origin and retains the source's exact
normalization. No trajectory, centering or time regularity is assumed.
-/

noncomputable section
namespace EulerLean.Patch.CanonicalRotatingDensity

open MeasureTheory Euler CenteredRotatingDensity
open scoped ENNReal

theorem canonicalVelocity_density {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) (b : Plane) (θ : ℝ) (y : Plane) :
    Integrable (fun z : Plane => density μ b θ z • kernel (y - z)) volume ∧
      Integrable (fun x : Plane => μ x • kernel (coordinates b θ y - x)) volume ∧
      canonicalVelocity (density μ b θ) y =
        (rotation (Circle.exp θ)).symm (canonicalVelocity μ (coordinates b θ y)) := by
  have hr1 := (memLp_density_iff μ b θ 1).mpr h1
  have hrTop := (memLp_density_iff μ b θ ⊤).mpr hTop
  have hi := integrable_vorticity_smul_kernel_of_memLp_one_top hr1 hrTop y
  have hp := integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop (coordinates b θ y)
  refine ⟨hi, hp, ?_⟩
  apply (rotation (Circle.exp θ)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (rotation (Circle.exp θ)).toContinuousLinearMap
    (∫ z : Plane, density μ b θ z • kernel (y - z)) = _
  rw [← (rotation (Circle.exp θ)).toContinuousLinearMap.integral_comp_comm hi]
  have he (z : Plane) :
      (rotation (Circle.exp θ)).toContinuousLinearMap (density μ b θ z • kernel (y - z)) =
        μ (coordinates b θ z) • kernel (coordinates b θ y - coordinates b θ z) := by
    have hd : coordinates b θ y - coordinates b θ z = rotation (Circle.exp θ) (y - z) := by
      simp only [coordinates_apply, map_sub]
      abel
    rw [hd, Vortex.RotationNormalization.kernel_rotation, map_smul]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall he)]
  exact (coordinates_measurePreserving b θ).integral_comp
    (coordinates b θ).toMeasurableEquiv.measurableEmbedding
    (fun x : Plane => μ x • kernel (coordinates b θ y - x))

/-- The full signed self correction, after the actual inverse rotation.
No nonzero-point restriction or unit-circulation assumption is needed. -/
theorem selfCorrection_density {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (b : Plane) (θ ε : ℝ) (y : Plane) :
    (rotation (Circle.exp θ)).symm
      (ε • (canonicalVelocity μ (coordinates b θ y) - kernel (coordinates b θ y - b))) =
      ε • (canonicalVelocity (density μ b θ) y - kernel y) := by
  rw [map_smul, map_sub, ← (canonicalVelocity_density h1 hTop b θ y).2.2]
  simp only [coordinates_apply, add_sub_cancel_left, Vortex.RotationNormalization.kernel_rotation,
    LinearIsometryEquiv.symm_apply_apply]

end EulerLean.Patch.CanonicalRotatingDensity
