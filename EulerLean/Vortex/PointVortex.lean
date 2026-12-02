import EulerLean.Foundation.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The isolated four-vortex vector field

Source: Section 2.1, equation (2.1), PDF page 11. Positive vortices sit at
`z, -z` and negative vortices at `w, -w`, each with unit circulation magnitude.
The algebraic vector field is derived from the normalized kernel, not postulated.
-/

noncomputable section

namespace EulerLean.Vortex

/-- Velocity at the first positive vortex from the other three vortices. -/
def positiveVelocity (z w : Plane) : Plane :=
  kernel (2 * z) - kernel (z - w) - kernel (z + w)

/-- Velocity at the first negative vortex from the other three vortices. -/
def negativeVelocity (z w : Plane) : Plane :=
  -kernel (2 * w) + kernel (w - z) + kernel (w + z)

/-- The singular kernel has exactly degree minus one under real dilation. -/
theorem kernel_real_dilation (r : ℝ) (z : Plane) :
    kernel ((r : ℂ) * z) = (r⁻¹ : ℝ) • kernel z := by
  rw [kernel_eq_I_div_conj, kernel_eq_I_div_conj, Complex.real_smul]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv,
    mul_inv_rev, div_eq_mul_inv]
  ring

/-- The rational positive-vortex equation in (2.1), away from cross collisions. -/
theorem positiveVelocity_eq (z w : Plane)
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    positiveVelocity z w =
      Complex.I / (2 * star z) - 2 * Complex.I * star z / ((star z) ^ 2 - (star w) ^ 2) := by
  have hm' : star z - star w ≠ 0 := by simpa using star_ne_zero.mpr hm
  have hp' : star z + star w ≠ 0 := by simpa using star_ne_zero.mpr hp
  have hd : (star z) ^ 2 - (star w) ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hp' hm'
  simp only [positiveVelocity, kernel_eq_I_div_conj, star_mul, star_ofNat, star_sub, star_add]
  have hsum : Complex.I / (star z - star w) + Complex.I / (star z + star w) =
      2 * Complex.I * star z / ((star z) ^ 2 - (star w) ^ 2) := by
    field_simp
    ring
  rw [← hsum]
  ring

/-- The rational negative-vortex equation in (2.1), with the same signs as the source. -/
theorem negativeVelocity_eq (z w : Plane)
    (hm : w - z ≠ 0) (hp : w + z ≠ 0) :
    negativeVelocity z w =
      -Complex.I / (2 * star w) + 2 * Complex.I * star w / ((star w) ^ 2 - (star z) ^ 2) := by
  have h := positiveVelocity_eq w z hm hp
  unfold positiveVelocity negativeVelocity at *
  linear_combination -h

/-- Central symmetry is preserved by the isolated positive-vortex vector field. -/
theorem positiveVelocity_neg (z w : Plane) :
    positiveVelocity (-z) (-w) = -positiveVelocity z w := by
  have hsub : -z - -w = -(z - w) := by ring
  simp only [positiveVelocity, mul_neg, hsub, ← neg_add, kernel_neg]
  abel

/-- Central symmetry is preserved by the isolated negative-vortex vector field. -/
theorem negativeVelocity_neg (z w : Plane) :
    negativeVelocity (-z) (-w) = -negativeVelocity z w := by
  have hsub : -w - -z = -(w - z) := by ring
  simp only [negativeVelocity, mul_neg, hsub, ← neg_add, kernel_neg]

/-- Common centroid of four labeled components. -/
def centroid (b₁ b₂ b₃ b₄ : Plane) : Plane := (b₁ + b₂ + b₃ + b₄) / 4

/-- Offset of positive and negative same-sign midpoints, in physical length units. -/
def midpointOffset (b₁ b₂ b₃ b₄ : Plane) : Plane := (b₁ + b₂ - b₃ - b₄) / 2

/-- The common centroid does not absorb the signed impulse (source p.11). -/
theorem signed_impulse_eq (Γ : ℝ) (b₁ b₂ b₃ b₄ : Plane) :
    Γ • b₁ + Γ • b₂ - Γ • b₃ - Γ • b₄ =
      (2 * Γ) • midpointOffset b₁ b₂ b₃ b₄ := by
  simp only [midpointOffset, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem first_centroid_reconstruction (b₁ b₂ b₃ b₄ : Plane) :
    centroid b₁ b₂ b₃ b₄ + midpointOffset b₁ b₂ b₃ b₄ / 2 + (b₁ - b₂) / 2 = b₁ := by
  unfold centroid midpointOffset
  ring

theorem second_centroid_reconstruction (b₁ b₂ b₃ b₄ : Plane) :
    centroid b₁ b₂ b₃ b₄ + midpointOffset b₁ b₂ b₃ b₄ / 2 - (b₁ - b₂) / 2 = b₂ := by
  unfold centroid midpointOffset
  ring

theorem third_centroid_reconstruction (b₁ b₂ b₃ b₄ : Plane) :
    centroid b₁ b₂ b₃ b₄ - midpointOffset b₁ b₂ b₃ b₄ / 2 + (b₃ - b₄) / 2 = b₃ := by
  unfold centroid midpointOffset
  ring

theorem fourth_centroid_reconstruction (b₁ b₂ b₃ b₄ : Plane) :
    centroid b₁ b₂ b₃ b₄ - midpointOffset b₁ b₂ b₃ b₄ / 2 - (b₃ - b₄) / 2 = b₄ := by
  unfold centroid midpointOffset
  ring

end EulerLean.Vortex
