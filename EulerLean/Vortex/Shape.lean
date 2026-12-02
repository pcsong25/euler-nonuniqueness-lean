import EulerLean.Vortex.PointVortex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algebra of the intrinsic shape coordinates

Source: (2.2), (2.6), (2.8), PDF pages 12–13. These formulas use the
positive-radius chart `A > 0`, `R > 0`. The proof that trajectories of the
point-vortex field induce the shape ODE is a separate obligation.
-/

noncomputable section

namespace EulerLean.Vortex

def shapeX (A R : ℝ) : ℝ := (R - A) / Real.sqrt (A * R)

def shapeY (A R φ : ℝ) : ℝ := Real.sqrt (R / A) * Real.sin (φ - Real.pi / 2)

def shapeU (A R φ : ℝ) : ℝ := shapeX A R - shapeY A R φ

def shapeV (A R φ : ℝ) : ℝ := shapeX A R + shapeY A R φ

/-- The invariant energy combination in Proposition 2.1; not the scale exponent E. -/
def shapeEnergy (A R φ : ℝ) : ℝ :=
  (A ^ 2 + R ^ 2 * Real.sin φ ^ 2) / R

/-- The coefficient a in the exact saddle equations (2.6). -/
def saddleRate (A R φ : ℝ) : ℝ :=
  2 * (R + A) * Real.sqrt (A ^ 2 + R ^ 2) * Real.sin φ /
    (R ^ 2 * shapeEnergy A R φ)

/-- The reference expanding rate, λ = 2√2, at A = 1. -/
def lambda : ℝ := 2 * Real.sqrt 2

theorem shapeY_eq_neg_cos (A R φ : ℝ) :
    shapeY A R φ = -Real.sqrt (R / A) * Real.cos φ := by
  simp only [shapeY, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, mul_one, zero_sub, mul_neg, neg_mul]

theorem shapeX_sq (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    shapeX A R ^ 2 = (R - A) ^ 2 / (A * R) := by
  rw [shapeX, div_pow, Real.sq_sqrt (mul_pos hA hR).le]

theorem shapeY_sq (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    shapeY A R φ ^ 2 = R / A * Real.cos φ ^ 2 := by
  rw [shapeY_eq_neg_cos, mul_pow, neg_sq, Real.sq_sqrt (div_pos hR hA).le]

/-- The exact factorization (2.8); no division by U or V occurs. -/
theorem shapeU_mul_shapeV (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    shapeU A R φ * shapeV A R φ = shapeEnergy A R φ / A - 2 := by
  have hx := shapeX_sq A R hA hR
  have hy := shapeY_sq A R φ hA hR
  have ht := Real.sin_sq_add_cos_sq φ
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hR0 : R ≠ 0 := ne_of_gt hR
  unfold shapeU shapeV
  rw [show (shapeX A R - shapeY A R φ) * (shapeX A R + shapeY A R φ) =
    shapeX A R ^ 2 - shapeY A R φ ^ 2 by ring, hx, hy]
  unfold shapeEnergy
  field_simp
  nlinarith [sq_nonneg R]

theorem shapeEnergy_pos (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    0 < shapeEnergy A R φ := by
  unfold shapeEnergy
  apply div_pos _ hR
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hA) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem saddleRate_pos (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R)
    (hφ : 0 < Real.sin φ) : 0 < saddleRate A R φ := by
  unfold saddleRate
  have hs : 0 < Real.sqrt (A ^ 2 + R ^ 2) :=
    Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos hA) (sq_pos_of_pos hR))
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (add_pos hR hA)) hs) hφ)
    (mul_pos (sq_pos_of_pos hR) (shapeEnergy_pos A R φ hA hR))

@[simp] theorem shapeX_reference (A : ℝ) : shapeX A A = 0 := by
  simp [shapeX]

@[simp] theorem shapeY_reference (A : ℝ) : shapeY A A (Real.pi / 2) = 0 := by
  simp [shapeY]

@[simp] theorem shapeU_reference (A : ℝ) : shapeU A A (Real.pi / 2) = 0 := by
  simp [shapeU]

@[simp] theorem shapeV_reference (A : ℝ) : shapeV A A (Real.pi / 2) = 0 := by
  simp [shapeV]

theorem shapeEnergy_reference (A : ℝ) (hA : 0 < A) :
    shapeEnergy A A (Real.pi / 2) = 2 * A := by
  simp only [shapeEnergy, Real.sin_pi_div_two, one_pow, mul_one]
  field_simp
  ring

theorem saddleRate_reference (A : ℝ) (hA : 0 < A) :
    saddleRate A A (Real.pi / 2) = 2 * Real.sqrt 2 / A := by
  have hs : Real.sqrt (A ^ 2 + A ^ 2) = A * Real.sqrt 2 := by
    rw [show A ^ 2 + A ^ 2 = A ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  simp only [saddleRate, shapeEnergy_reference A hA, hs, Real.sin_pi_div_two, mul_one]
  field_simp
  ring

theorem saddleRate_at_unit_reference : saddleRate 1 1 (Real.pi / 2) = lambda := by
  rw [saddleRate_reference 1 (by norm_num), div_one]
  rfl

theorem lambda_pos : 0 < lambda := by
  unfold lambda
  positivity

end EulerLean.Vortex
