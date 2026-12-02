import EulerLean.Foundation.Plane
import Mathlib.Tactic.Ring

/-!
# Polynomial intrinsic geometry of two same-sign vortex axes

Source: Section 2.1, equations (2.2) and the denominator identity in the proof
of Proposition 2.1, PDF pp. 12–13. The auxiliary signed coordinates `B` and `C`
are the real and imaginary parts of `2 z conjugate(w)`. With the source's lifted
relative angle they equal `R cos φ` and `R sin φ`; their definitions require no
choice of angle. These are geometric identities, not a flow-existence theorem.
-/

noncomputable section

namespace EulerLean.Vortex.Intrinsic

/-- The squared-radius difference, the source's conserved shape variable A. -/
def A (z w : Plane) : ℝ := Complex.normSq z - Complex.normSq w

/-- Signed radial pairing, equal to `R cos φ` in a relative-angle chart. -/
def B (z w : Plane) : ℝ := 2 * (z * star w).re

/-- Signed oriented pairing, equal to `R sin φ` in a relative-angle chart. -/
def C (z w : Plane) : ℝ := 2 * (z * star w).im

/-- The sum of the two squared radii, equal to `sqrt(A² + R²)`. -/
def S (z w : Plane) : ℝ := Complex.normSq z + Complex.normSq w

/-- Twice the positive radius product in (2.2). -/
def R (z w : Plane) : ℝ := 2 * ‖z‖ * ‖w‖

/-- The squared interaction denominator `|z²-w²|²`. -/
def Delta (z w : Plane) : ℝ := Complex.normSq (z ^ 2 - w ^ 2)

theorem R_nonneg (z w : Plane) : 0 ≤ R z w := by
  exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg z)) (norm_nonneg w)

theorem R_pos {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0) : 0 < R z w := by
  exact mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hz)) (norm_pos_iff.mpr hw)

/-- The radius product squared is a polynomial in the squared radii. -/
theorem R_sq (z w : Plane) :
    R z w ^ 2 = 4 * Complex.normSq z * Complex.normSq w := by
  simp only [R, mul_pow, ← Complex.normSq_eq_norm_sq]
  ring

/-- The positive sum variable is the square root used in the reduced equations. -/
theorem S_sq_eq_A_sq_add_R_sq (z w : Plane) :
    S z w ^ 2 = A z w ^ 2 + R z w ^ 2 := by
  rw [R_sq]
  unfold S A
  ring

theorem S_nonneg (z w : Plane) : 0 ≤ S z w :=
  add_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)

/-- This identifies the polynomial sum variable with the source's positive square root. -/
theorem S_eq_sqrt_A_sq_add_R_sq (z w : Plane) :
    S z w = Real.sqrt (A z w ^ 2 + R z w ^ 2) := by
  rw [← S_sq_eq_A_sq_add_R_sq, Real.sqrt_sq (S_nonneg z w)]

/-- The two signed cross-coordinates have Euclidean radius `R`. -/
theorem B_sq_add_C_sq (z w : Plane) : B z w ^ 2 + C z w ^ 2 = R z w ^ 2 := by
  rw [R_sq]
  simp only [B, C, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- The exact denominator in Proposition 2.1 is `A² + C²`. -/
theorem Delta_eq_A_sq_add_C_sq (z w : Plane) :
    Delta z w = A z w ^ 2 + C z w ^ 2 := by
  simp only [Delta, A, C, Complex.star_def, Complex.normSq_apply, pow_two,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The two opposite-sign interaction distances factor the denominator exactly. -/
theorem normSq_sub_mul_normSq_add (z w : Plane) :
    Complex.normSq (z - w) * Complex.normSq (z + w) = Delta z w := by
  rw [← Complex.normSq_mul]
  unfold Delta
  congr 1
  ring

theorem normSq_sub_eq_S_sub_B (z w : Plane) :
    Complex.normSq (z - w) = S z w - B z w := by
  simpa only [S, B, Complex.star_def] using Complex.normSq_sub z w

theorem normSq_add_eq_S_add_B (z w : Plane) :
    Complex.normSq (z + w) = S z w + B z w := by
  simpa only [S, B, Complex.star_def] using Complex.normSq_add z w

/-- An alternative polynomial expression for the interaction denominator. -/
theorem Delta_eq_S_sq_sub_B_sq (z w : Plane) :
    Delta z w = S z w ^ 2 - B z w ^ 2 := by
  rw [← normSq_sub_mul_normSq_add, normSq_sub_eq_S_sub_B, normSq_add_eq_S_add_B]
  ring

theorem Delta_nonneg (z w : Plane) : 0 ≤ Delta z w :=
  Complex.normSq_nonneg _

/-- The denominator is strictly positive on the genuine cross-collision-free set. -/
theorem Delta_pos {z w : Plane} (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    0 < Delta z w := by
  rw [← normSq_sub_mul_normSq_add]
  exact mul_pos (Complex.normSq_pos.mpr hm) (Complex.normSq_pos.mpr hp)

end EulerLean.Vortex.Intrinsic
