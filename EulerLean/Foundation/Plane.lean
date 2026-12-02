import Mathlib.Analysis.Complex.Basic

/-!
# The paper's oriented Euclidean plane and normalized Biot–Savart kernel

Source: Definition 1.1, equation (1.1), p. 3; Section 2.1, p. 11.
We identify the real Euclidean plane with `ℂ`, with coordinates `(re, im)`.
Complex norm is the Euclidean norm, as `normSq_eq_norm_sq` below records.
-/

namespace EulerLean

/-- The real plane, represented by complex coordinates with their Euclidean norm. -/
abbrev Plane := ℂ

/-- Counterclockwise rotation through a right angle: `(x,y) ↦ (-y,x)`. -/
def perp (z : Plane) : Plane := Complex.I * z

@[simp] theorem perp_re (z : Plane) : (perp z).re = -z.im := by
  simp [perp]

@[simp] theorem perp_im (z : Plane) : (perp z).im = z.re := by
  simp [perp]

@[simp] theorem perp_zero : perp 0 = 0 := by simp [perp]

@[simp] theorem perp_neg (z : Plane) : perp (-z) = -perp z := by
  simp [perp]

@[simp] theorem perp_perp (z : Plane) : perp (perp z) = -z := by
  simp [perp, ← mul_assoc]

/-- Squared Euclidean radius in the chosen real coordinates. -/
theorem normSq_eq_coordinates (z : Plane) :
    Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  simp [Complex.normSq_apply, pow_two]

theorem normSq_eq_norm_sq (z : Plane) : Complex.normSq z = ‖z‖ ^ 2 :=
  Complex.normSq_eq_norm_sq z

/-- The normalized kernel in (1.1), extended by zero at the origin. -/
noncomputable def kernel (z : Plane) : Plane := (Complex.normSq z)⁻¹ • perp z

@[simp] theorem kernel_zero : kernel 0 = 0 := by simp [kernel]

@[simp] theorem kernel_re (z : Plane) :
    (kernel z).re = -z.im / (z.re ^ 2 + z.im ^ 2) := by
  change (((Complex.normSq z)⁻¹ : ℝ) • perp z).re = _
  rw [Complex.smul_re, perp_re, smul_eq_mul, normSq_eq_coordinates, div_eq_mul_inv]
  exact mul_comm _ _

@[simp] theorem kernel_im (z : Plane) :
    (kernel z).im = z.re / (z.re ^ 2 + z.im ^ 2) := by
  change (((Complex.normSq z)⁻¹ : ℝ) • perp z).im = _
  rw [Complex.smul_im, perp_im, smul_eq_mul, normSq_eq_coordinates, div_eq_mul_inv]
  exact mul_comm _ _

@[simp] theorem kernel_neg (z : Plane) : kernel (-z) = -kernel z := by
  simp [kernel]

/-- Complex form of the exact kernel used for the point-vortex ODE in Section 2.1. -/
theorem kernel_eq_I_div_conj (z : Plane) :
    kernel z = Complex.I / star z := by
  rw [div_eq_mul_inv, Complex.inv_def]
  simp [kernel, perp, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc]

end EulerLean
