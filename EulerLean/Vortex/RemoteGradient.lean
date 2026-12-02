import EulerLean.Foundation.KernelGradient
import EulerLean.Vortex.SignedMoment

/-!
# Actual remote gradient and signed moment cancellation

Source: Proposition 2.4, (2.18), PDF pp.17–18. The leading operator below
is extracted from the actual real signed tensor. Its identification with
the source's third-derivative contraction is a separate obligation.
-/

noncomputable section

namespace EulerLean.Vortex.RemoteGradient

open ConfigurationField SignedMoment KernelGradient

/-- The complex trace-free coefficient of a real planar tensor. -/
def momentCoefficient (T : Plane →L[ℝ] Plane) : Plane :=
  ((T 1).re - (T Complex.I).im : ℝ) - (2 * (T 1).im : ℝ) * Complex.I

theorem momentCoefficient_secondMoment (y : Configuration) :
    momentCoefficient (secondMoment y) =
      (star (y 0)) ^ 2 + (star (y 1)) ^ 2 - (star (y 2)) ^ 2 - (star (y 3)) ^ 2 := by
  rw [secondMoment_eq]
  apply Complex.ext <;>
    simp [momentCoefficient, tensor_apply, Complex.inner, Complex.mul_re,
      Complex.mul_im, Complex.real_smul, pow_two] <;> ring

/-- The actual quadratic leading operator, expressed through the signed moment. -/
def leading (x : Plane) (T : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  antiLinear (-3 * Complex.I * momentCoefficient T / (star x) ^ 4)

theorem quadratic_signed_sum (x : Plane) (y : Configuration)
    (hI : signedImpulse y = 0) :
    quadratic x (y 0) + quadratic x (y 1) - quadratic x (y 2) - quadratic x (y 3) =
      leading x (secondMoment y) := by
  have hconj : star (y 0) + star (y 1) - star (y 2) - star (y 3) = 0 := by
    have h := congrArg star hI
    simpa only [signedImpulse_eq, star_add, star_sub, star_zero] using h
  ext v
  simp only [quadratic, leading, momentCoefficient_secondMoment, antiLinear_apply,
    add_apply, sub_apply]
  linear_combination (-2 * Complex.I / (star x) ^ 3 * star v) * hconj

/-- The genuine signed gradient sum has a cubic remainder after zero signed
mass and zero signed impulse cancel its lower-order terms. -/
theorem norm_signed_gradient_sub_le {x : Plane} {D : ℝ} (hD : 0 < D) (hx : ‖x‖ = D)
    (y : Configuration) (hI : signedImpulse y = 0) (hsize : ∀ i, ‖y i‖ ≤ D / 2) :
    ‖(fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        leading x (secondMoment y)‖ ≤
      24 / D ^ 5 * (‖y 0‖ ^ 3 + ‖y 1‖ ^ 3 + ‖y 2‖ ^ 3 + ‖y 3‖ ^ 3) := by
  let E : Fin 4 → Plane →L[ℝ] Plane := fun i => fderiv ℝ kernel (x - y i) - quadratic x (y i)
  have hE (i : Fin 4) : ‖E i‖ ≤ 24 * ‖y i‖ ^ 3 / D ^ 5 :=
    norm_gradient_sub_quadratic_le hD hx (hsize i)
  have heq : (fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        leading x (secondMoment y) = E 0 + E 1 - E 2 - E 3 := by
    rw [← quadratic_signed_sum x y hI]
    dsimp only [E]
    abel
  rw [heq]
  have h₁ := norm_add_le (E 0) (E 1)
  have h₂ := norm_sub_le (E 0 + E 1) (E 2)
  have h₃ := norm_sub_le (E 0 + E 1 - E 2) (E 3)
  have hsum := add_le_add (add_le_add (add_le_add (hE 0) (hE 1)) (hE 2)) (hE 3)
  calc
    _ ≤ ‖E 0‖ + ‖E 1‖ + ‖E 2‖ + ‖E 3‖ := by linarith
    _ ≤ 24 * ‖y 0‖ ^ 3 / D ^ 5 + 24 * ‖y 1‖ ^ 3 / D ^ 5 +
        24 * ‖y 2‖ ^ 3 / D ^ 5 + 24 * ‖y 3‖ ^ 3 / D ^ 5 := hsum
    _ = _ := by ring

end EulerLean.Vortex.RemoteGradient
