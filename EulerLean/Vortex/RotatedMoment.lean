import EulerLean.Vortex.MomentGrowth
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Rotation and time scaling of the actual signed-moment remainder

Source: Proposition 2.4, equation (2.17), PDF pp.17–18. Conjugation uses
the genuine Euclidean operator norm. The final bound is uniform in the
rotation angle, positive scale, and nonnegative time, for one fixed actual
outgoing orbit. The remote Taylor expansion is a separate obligation.
-/

noncomputable section

namespace EulerLean.Vortex.SignedMoment

open Set Intrinsic

/-- Change both the input and output coordinates by the same plane isometry. -/
def isometryConjugate (Q : Plane ≃ₗᵢ[ℝ] Plane) (T : Plane →L[ℝ] Plane) :
    Plane →L[ℝ] Plane :=
  (Q : Plane →L[ℝ] Plane).comp (T.comp (Q.symm : Plane →L[ℝ] Plane))

@[simp] theorem isometryConjugate_apply (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (T : Plane →L[ℝ] Plane) (v : Plane) :
    isometryConjugate Q T v = Q (T (Q.symm v)) := rfl

theorem isometryConjugate_add (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (S T : Plane →L[ℝ] Plane) :
    isometryConjugate Q (S + T) = isometryConjugate Q S + isometryConjugate Q T := by
  ext v
  simp [isometryConjugate_apply]

theorem isometryConjugate_sub (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (S T : Plane →L[ℝ] Plane) :
    isometryConjugate Q (S - T) = isometryConjugate Q S - isometryConjugate Q T := by
  ext v
  simp [isometryConjugate_apply]

theorem isometryConjugate_smul (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (c : ℝ) (T : Plane →L[ℝ] Plane) :
    isometryConjugate Q (c • T) = c • isometryConjugate Q T := by
  ext v
  change Q (c • T (Q.symm v)) = c • Q (T (Q.symm v))
  exact Q.toLinearEquiv.map_smul c _

/-- Changing Euclidean coordinates preserves the genuine operator norm exactly. -/
@[simp] theorem norm_isometryConjugate (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (T : Plane →L[ℝ] Plane) : ‖isometryConjugate Q T‖ = ‖T‖ := by
  simp only [isometryConjugate,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- An actual rank-one tensor transforms by isometric conjugation. -/
theorem tensor_isometry (Q : Plane ≃ₗᵢ[ℝ] Plane) (x y : Plane) :
    tensor (Q x) (Q y) = isometryConjugate Q (tensor x y) := by
  ext v
  simp only [tensor_apply, isometryConjugate_apply, Q.inner_map_eq_flip]
  exact (Q.toLinearEquiv.map_smul _ _).symm

/-- Covariance retains the actual four labels and their signed strengths. -/
theorem secondMoment_isometry (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (y : ConfigurationField.Configuration) :
    secondMoment (fun i => Q (y i)) = isometryConjugate Q (secondMoment y) := by
  simp only [secondMoment_eq, tensor_isometry, isometryConjugate_add,
    isometryConjugate_sub]

theorem norm_secondMoment_isometry (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (y : ConfigurationField.Configuration) :
    ‖secondMoment (fun i => Q (y i))‖ = ‖secondMoment y‖ := by
  rw [secondMoment_isometry, norm_isometryConjugate]

/-- The actual orientation-preserving rotation commutes with the source's perp. -/
theorem rotation_perp (θ : ℝ) (x : Plane) :
    rotation (Circle.exp θ) (perp x) = perp (rotation (Circle.exp θ) x) := by
  simp only [rotation_apply, perp]
  ring

theorem modeTensor_rotation (θ : ℝ) (e : Plane) :
    modeTensor (rotation (Circle.exp θ) e) =
      isometryConjugate (rotation (Circle.exp θ)) (modeTensor e) := by
  simp only [modeTensor, ← rotation_perp, tensor_isometry, isometryConjugate_add]

/-- The entire moment remainder, including its leading mode, has invariant norm. -/
theorem norm_rotated_moment_remainder (θ c : ℝ)
    (y : ConfigurationField.Configuration) (e : Plane) :
    ‖secondMoment (fun i => rotation (Circle.exp θ) (y i)) -
        c • modeTensor (rotation (Circle.exp θ) e)‖ =
      ‖secondMoment y - c • modeTensor e‖ := by
  rw [secondMoment_isometry, modeTensor_rotation,
    ← isometryConjugate_smul, ← isometryConjugate_sub, norm_isometryConjugate]

/-- Rotation of the actual outgoing positions preserves the proved uniform bound. -/
theorem actual_rotated_moment_remainder_bound {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    ∀ θ : ℝ, ∀ t ∈ Ici 0,
      ‖secondMoment (fun i => rotation (Circle.exp θ)
          (ConfigurationField.centralState (u t).1 (u t).2 i)) -
        (2 * t) • modeTensor (rotation (Circle.exp θ)
          (OutgoingAsymptotics.outDirection u))‖ ≤
        4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K := by
  intro θ t ht
  rw [norm_rotated_moment_remainder]
  exact actual_moment_remainder_bound ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀ t ht

/-- Equation (2.17)'s O(r) bound for actual rotated positions at time t/r.
The same constant works for every angle, positive scale, and nonnegative time. -/
theorem actual_scaled_rotated_moment_remainder_bound {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    ∀ θ : ℝ, ∀ r : ℝ, 0 < r → ∀ t ∈ Ici 0,
      ‖r • secondMoment (fun i => rotation (Circle.exp θ)
          (ConfigurationField.centralState (u (t / r)).1 (u (t / r)).2 i)) -
        (2 * t) • modeTensor (rotation (Circle.exp θ)
          (OutgoingAsymptotics.outDirection u))‖ ≤
        r * (4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K) := by
  intro θ r hr t ht
  have hscalar : r * (2 * (t / r)) = 2 * t := by
    field_simp
  have htime : t / r ∈ Ici (0 : ℝ) := div_nonneg ht hr.le
  have h := actual_rotated_moment_remainder_bound ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
    θ (t / r) htime
  have heq : r • secondMoment (fun i => rotation (Circle.exp θ)
        (ConfigurationField.centralState (u (t / r)).1 (u (t / r)).2 i)) -
      (2 * t) • modeTensor (rotation (Circle.exp θ) (OutgoingAsymptotics.outDirection u)) =
      r • (secondMoment (fun i => rotation (Circle.exp θ)
        (ConfigurationField.centralState (u (t / r)).1 (u (t / r)).2 i)) -
      (2 * (t / r)) • modeTensor
        (rotation (Circle.exp θ) (OutgoingAsymptotics.outDirection u))) := by
    rw [smul_sub, smul_smul, hscalar]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left h hr.le

end EulerLean.Vortex.SignedMoment
