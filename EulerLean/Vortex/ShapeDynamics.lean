import EulerLean.Vortex.Shape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The reduced saddle calculation

Source: Proposition 2.1, equations (2.6)–(2.8), pp.13–14. The reduced
radial and angular fields below are the right sides of (2.7). Their derivation
from the complex point-vortex equations remains a separate obligation.
-/

noncomputable section

namespace EulerLean.Vortex

/-- The right side of the radial equation in (2.7). -/
def shapeRadiusVelocity (A R φ : ℝ) : ℝ :=
  2 * Real.sqrt (A ^ 2 + R ^ 2) * Real.sin (2 * φ) / shapeEnergy A R φ

/-- The right side of the relative-angle equation in (2.7). -/
def shapeAngleVelocity (A R φ : ℝ) : ℝ :=
  2 * Real.sqrt (A ^ 2 + R ^ 2) * (A ^ 2 - R ^ 2 * Real.sin φ ^ 2) /
    (R ^ 2 * (A ^ 2 + R ^ 2 * Real.sin φ ^ 2))

/-- The right side of the orientation equation in (2.7). -/
def orientationVelocity (A R φ : ℝ) : ℝ :=
  -A / R ^ 2 - 2 * A * Real.cos φ ^ 2 / (shapeEnergy A R φ * R)

theorem sqrt_ratio_mul_sqrt_product (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Real.sqrt (R / A) * Real.sqrt (A * R) = R := by
  rw [← Real.sqrt_mul (div_nonneg hR.le hA.le)]
  have heq : R / A * (A * R) = R ^ 2 := by
    field_simp
  rw [heq, Real.sqrt_sq hR.le]

theorem sqrt_ratio_eq (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Real.sqrt (R / A) = R / Real.sqrt (A * R) := by
  apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hA hR)))).mpr
  exact sqrt_ratio_mul_sqrt_product A R hA hR

/-- Differentiate X without dividing by X or by either saddle coordinate. -/
theorem hasDerivAt_shapeX {R : ℝ → ℝ} {Rp A t : ℝ}
    (hR : HasDerivAt R Rp t) (hA : 0 < A) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeX A (R s))
      ((R t + A) * Rp / (2 * R t * Real.sqrt (A * R t))) t := by
  have hAR : 0 < A * R t := mul_pos hA hRt
  have hs : 0 < Real.sqrt (A * R t) := Real.sqrt_pos.mpr hAR
  have hs2 := Real.sq_sqrt hAR.le
  have hd := (hR.sub_const A).div ((hR.const_mul A).sqrt (ne_of_gt hAR)) (ne_of_gt hs)
  apply hd.congr_deriv
  field_simp [ne_of_gt hs, ne_of_gt hRt]
  rw [hs2]
  ring

/-- Substituting the radial equation gives X′ = −aY exactly. -/
theorem shapeX_rate_eq (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    (R + A) * shapeRadiusVelocity A R φ / (2 * R * Real.sqrt (A * R)) =
      -saddleRate A R φ * shapeY A R φ := by
  rw [shapeY_eq_neg_cos, sqrt_ratio_eq A R hA hR]
  unfold shapeRadiusVelocity saddleRate
  rw [Real.sin_two_mul]
  field_simp

theorem hasDerivAt_shapeX_of_reduced {R φ : ℝ → ℝ} {A t : ℝ}
    (hR : HasDerivAt R (shapeRadiusVelocity A (R t) (φ t)) t)
    (hA : 0 < A) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeX A (R s))
      (-saddleRate A (R t) (φ t) * shapeY A (R t) (φ t)) t :=
  (hasDerivAt_shapeX hR hA hRt).congr_deriv (shapeX_rate_eq A (R t) (φ t) hA hRt)

/-- The angular speed at the reference configuration, including its sign. -/
theorem orientationVelocity_reference (A : ℝ) (hA : 0 < A) :
    orientationVelocity A A (Real.pi / 2) = -1 / A := by
  simp only [orientationVelocity, Real.cos_pi_div_two, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_div, sub_zero]
  field_simp

theorem orientationVelocity_unit_reference : orientationVelocity 1 1 (Real.pi / 2) = -1 := by
  rw [orientationVelocity_reference 1 (by norm_num)]
  norm_num

/-- Diagonalize the exact off-diagonal system; no nonzero-coordinate assumption is used. -/
theorem hasDerivAt_expanding_mode {X Y : ℝ → ℝ} {a t : ℝ}
    (hX : HasDerivAt X (-a * Y t) t) (hY : HasDerivAt Y (-a * X t) t) :
    HasDerivAt (fun s => X s - Y s) (a * (X t - Y t)) t := by
  apply (hX.sub hY).congr_deriv
  ring

theorem hasDerivAt_contracting_mode {X Y : ℝ → ℝ} {a t : ℝ}
    (hX : HasDerivAt X (-a * Y t) t) (hY : HasDerivAt Y (-a * X t) t) :
    HasDerivAt (fun s => X s + Y s) (-a * (X t + Y t)) t := by
  apply (hX.add hY).congr_deriv
  ring

theorem hasDerivAt_shapeY {R φ : ℝ → ℝ} {Rp φp A t : ℝ}
    (hR : HasDerivAt R Rp t) (hφ : HasDerivAt φ φp t)
    (hA : 0 < A) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeY A (R s) (φ s))
      (Real.sqrt (R t / A) * (-Rp / (2 * R t) * Real.cos (φ t) + φp * Real.sin (φ t))) t := by
  have hdiv : 0 < R t / A := div_pos hRt hA
  have hs : 0 < Real.sqrt (R t / A) := Real.sqrt_pos.mpr hdiv
  have hs2 : A * Real.sqrt (R t / A) ^ 2 = R t := by
    rw [Real.sq_sqrt hdiv.le]
    field_simp
  have hd := ((hR.div_const A).sqrt (ne_of_gt hdiv)).neg.mul hφ.cos
  have hfun : (fun s => shapeY A (R s) (φ s)) =
      (fun s => -Real.sqrt (R s / A) * Real.cos (φ s)) := by
    funext s
    exact shapeY_eq_neg_cos A (R s) (φ s)
  rw [hfun]
  apply hd.congr_deriv
  simp only [Pi.neg_apply]
  field_simp [ne_of_gt hs, ne_of_gt hA, ne_of_gt hRt]
  linear_combination Rp * Real.cos (φ t) * hs2

/-- Substitution of both reduced equations gives Y′ = −aX exactly. -/
theorem shapeY_rate_eq (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Real.sqrt (R / A) * (-shapeRadiusVelocity A R φ / (2 * R) * Real.cos φ +
      shapeAngleVelocity A R φ * Real.sin φ) = -saddleRate A R φ * shapeX A R := by
  rw [sqrt_ratio_eq A R hA hR]
  unfold shapeRadiusVelocity shapeAngleVelocity saddleRate shapeX shapeEnergy
  rw [Real.sin_two_mul]
  field_simp
  linear_combination -Real.sin φ * R ^ 2 * Real.sin_sq_add_cos_sq φ

/-- The derivative of the exact reduced energy for differentiable scalar paths. -/
theorem hasDerivAt_shapeEnergy {R φ : ℝ → ℝ} {Rp φp A t : ℝ}
    (hR : HasDerivAt R Rp t) (hφ : HasDerivAt φ φp t) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeEnergy A (R s) (φ s))
      (Rp * (Real.sin (φ t) ^ 2 - A ^ 2 / R t ^ 2) +
        R t * Real.sin (2 * φ t) * φp) t := by
  have hd := ((hasDerivAt_const t (A ^ 2)).add ((hR.pow 2).mul (hφ.sin.pow 2))).div hR (ne_of_gt hRt)
  apply hd.congr_deriv
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  rw [Real.sin_two_mul]
  field_simp
  ring

/-- The reduced radial and angular fields cancel in the energy derivative. -/
theorem shapeEnergy_rate_eq_zero (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    shapeRadiusVelocity A R φ * (Real.sin φ ^ 2 - A ^ 2 / R ^ 2) +
      R * Real.sin (2 * φ) * shapeAngleVelocity A R φ = 0 := by
  unfold shapeRadiusVelocity shapeAngleVelocity shapeEnergy
  field_simp
  ring


theorem hasDerivAt_shapeY_of_reduced {R φ : ℝ → ℝ} {A t : ℝ}
    (hR : HasDerivAt R (shapeRadiusVelocity A (R t) (φ t)) t)
    (hφ : HasDerivAt φ (shapeAngleVelocity A (R t) (φ t)) t)
    (hA : 0 < A) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeY A (R s) (φ s))
      (-saddleRate A (R t) (φ t) * shapeX A (R t)) t :=
  (hasDerivAt_shapeY hR hφ hA hRt).congr_deriv (shapeY_rate_eq A (R t) (φ t) hA hRt)

/-- U′ = aU for the actual reduced equations, including U = 0. -/
theorem hasDerivAt_shapeU_of_reduced {R φ : ℝ → ℝ} {A t : ℝ}
    (hR : HasDerivAt R (shapeRadiusVelocity A (R t) (φ t)) t)
    (hφ : HasDerivAt φ (shapeAngleVelocity A (R t) (φ t)) t)
    (hA : 0 < A) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeU A (R s) (φ s))
      (saddleRate A (R t) (φ t) * shapeU A (R t) (φ t)) t := by
  exact hasDerivAt_expanding_mode (hasDerivAt_shapeX_of_reduced hR hA hRt)
    (hasDerivAt_shapeY_of_reduced hR hφ hA hRt)

/-- V′ = −aV for the actual reduced equations, including V = 0. -/
theorem hasDerivAt_shapeV_of_reduced {R φ : ℝ → ℝ} {A t : ℝ}
    (hR : HasDerivAt R (shapeRadiusVelocity A (R t) (φ t)) t)
    (hφ : HasDerivAt φ (shapeAngleVelocity A (R t) (φ t)) t)
    (hA : 0 < A) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeV A (R s) (φ s))
      (-saddleRate A (R t) (φ t) * shapeV A (R t) (φ t)) t := by
  exact hasDerivAt_contracting_mode (hasDerivAt_shapeX_of_reduced hR hA hRt)
    (hasDerivAt_shapeY_of_reduced hR hφ hA hRt)

/-- E′ = 0 along paths satisfying the reduced equations. -/
theorem hasDerivAt_shapeEnergy_of_reduced {R φ : ℝ → ℝ} {A t : ℝ}
    (hR : HasDerivAt R (shapeRadiusVelocity A (R t) (φ t)) t)
    (hφ : HasDerivAt φ (shapeAngleVelocity A (R t) (φ t)) t)
    (hA : 0 < A) (hRt : 0 < R t) :
    HasDerivAt (fun s => shapeEnergy A (R s) (φ s)) 0 t :=
  (hasDerivAt_shapeEnergy hR hφ hRt).congr_deriv
    (shapeEnergy_rate_eq_zero A (R t) (φ t) hA hRt)

end EulerLean.Vortex
