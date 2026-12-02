import EulerLean.Foundation.KernelTaylorRemainder
import EulerLean.Vortex.RemoteContraction
import EulerLean.Vortex.GeneralPairs

/-!
# The sharper neutral-pair remote-gradient remainder

Source: Proposition 2.4, (2.19), PDF pp.17–18. Both neutral pairs retain
their actual labels (0,2) and (1,3). The estimate follows by subtracting
the true Taylor remainders within each pair, under only the endpoint
source-size condition. It applies to the full configuration space.
-/

noncomputable section

namespace EulerLean.Vortex.RemoteGradient

open ConfigurationField SignedMoment KernelGradient GeneralPairs

/-- The two actual signed pairs improve the cubic remainder to pair length
times squared pair size. The only cancellations assumed are the actual
zero signed impulse and the built-in zero signed mass. -/
theorem norm_signed_gradient_sub_le_pair {x : Plane} {D : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (y : Configuration) (hI : signedImpulse y = 0)
    (hsize : ∀ i, ‖y i‖ ≤ D / 2) :
    ‖(fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        leading x (secondMoment y)‖ ≤
      192 / D ^ 5 * (‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 +
        ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2) := by
  have h₁p : m₁ y + d₁ y / 2 = y 0 := by unfold m₁ d₁; ring
  have h₁m : m₁ y - d₁ y / 2 = y 2 := by unfold m₁ d₁; ring
  have h₂p : m₂ y + d₂ y / 2 = y 1 := by unfold m₂ d₂; ring
  have h₂m : m₂ y - d₂ y / 2 = y 3 := by unfold m₂ d₂; ring
  have hpair₁ := norm_gradient_remainder_pair_le hD hx
    (by rw [h₁p]; exact hsize 0) (by rw [h₁m]; exact hsize 2)
  have hpair₂ := norm_gradient_remainder_pair_le hD hx
    (by rw [h₂p]; exact hsize 1) (by rw [h₂m]; exact hsize 3)
  rw [h₁p, h₁m] at hpair₁
  rw [h₂p, h₂m] at hpair₂
  let E : Fin 4 → Plane →L[ℝ] Plane := fun i => fderiv ℝ kernel (x - y i) - quadratic x (y i)
  have heq : (fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        leading x (secondMoment y) = (E 0 - E 2) + (E 1 - E 3) := by
    rw [← quadratic_signed_sum x y hI]
    dsimp only [E]
    abel
  rw [heq]
  calc
    _ ≤ ‖E 0 - E 2‖ + ‖E 1 - E 3‖ := norm_add_le _ _
    _ ≤ 192 * ‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 / D ^ 5 +
        192 * ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2 / D ^ 5 := add_le_add hpair₁ hpair₂
    _ = _ := by ring

/-- The same sharper remainder for the genuine third-derivative contraction. -/
theorem norm_signed_gradient_sub_thirdContraction_le_pair {x : Plane} {D : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (y : Configuration) (hI : signedImpulse y = 0)
    (hsize : ∀ i, ‖y i‖ ≤ D / 2) :
    ‖(fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        thirdContraction x (secondMoment y)‖ ≤
      192 / D ^ 5 * (‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 +
        ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2) := by
  rw [thirdContraction_secondMoment (norm_pos_iff.mp (hx ▸ hD))]
  exact norm_signed_gradient_sub_le_pair hD hx y hI hsize

/-- The source circulation factor is retained in the operator-norm bound. -/
theorem norm_circulation_signed_gradient_sub_le_pair {x : Plane} {D γ : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (hγ : 0 ≤ γ)
    (y : Configuration) (hI : signedImpulse y = 0) (hsize : ∀ i, ‖y i‖ ≤ D / 2) :
    ‖γ • ((fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        thirdContraction x (secondMoment y))‖ ≤
      192 * γ / D ^ 5 * (‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 +
        ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
  exact (mul_le_mul_of_nonneg_left
    (norm_signed_gradient_sub_thirdContraction_le_pair hD hx y hI hsize) hγ).trans_eq (by ring)

theorem thirdContraction_real_smul (x : Plane) (γ : ℝ) (T : Plane →L[ℝ] Plane) :
    thirdContraction x (γ • T) = γ • thirdContraction x T := by
  simp only [thirdContraction, smul_apply, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  module

/-- Literal physical-circulation form of (2.19), whose moment is γ times
the actual signed tensor and whose leading term is the genuine contraction. -/
theorem norm_physical_signed_gradient_sub_le_pair {x : Plane} {D γ : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (hγ : 0 ≤ γ)
    (y : Configuration) (hI : signedImpulse y = 0) (hsize : ∀ i, ‖y i‖ ≤ D / 2) :
    ‖γ • (fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        thirdContraction x (γ • secondMoment y)‖ ≤
      192 * γ / D ^ 5 * (‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 +
        ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2) := by
  rw [thirdContraction_real_smul, ← smul_sub]
  exact norm_circulation_signed_gradient_sub_le_pair hD hx hγ y hI hsize

end EulerLean.Vortex.RemoteGradient
