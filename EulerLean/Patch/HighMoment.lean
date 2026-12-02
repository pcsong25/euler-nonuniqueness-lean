import EulerLean.Patch.KernelMoment

/-!
# The radial symmetrized high-moment kernel

Source: Section 7.1, PDF pp.78–79. Orthogonality permits using the smaller
radius in the inner-product estimate, while the elementary difference of
powers cancels the diagonal singularity. This proves the source's pointwise
radial-kernel bound, including its ν=24 instance. It does not assert a
transported high-moment estimate, the adapted-stream correction, or support
control.
-/

noncomputable section

namespace EulerLean.Patch.HighMoment

/-- The unscaled radial kernel after exchanging the two integration variables. -/
def radialPowerKernel (k : ℕ) (x y : Plane) : ℝ :=
  inner ℝ (‖x‖ ^ k • x - ‖y‖ ^ k • y) (kernel (x - y))

theorem inner_kernel_difference_eq (x y : Plane) :
    inner ℝ x (kernel (x - y)) = inner ℝ y (kernel (x - y)) := by
  have h := Vortex.inner_self_kernel (x - y)
  rw [inner_sub_left] at h
  linarith

theorem radialPowerKernel_eq (k : ℕ) (x y : Plane) :
    radialPowerKernel k x y =
      (‖x‖ ^ k - ‖y‖ ^ k) * inner ℝ x (kernel (x - y)) := by
  simp only [radialPowerKernel, inner_sub_left, real_inner_smul_left]
  rw [← inner_kernel_difference_eq]
  ring

theorem abs_inner_kernel_difference_le (x y : Plane) :
    |inner ℝ x (kernel (x - y))| ≤ min ‖x‖ ‖y‖ * ‖x - y‖⁻¹ := by
  by_cases hxy : ‖x‖ ≤ ‖y‖
  · rw [min_eq_left hxy]
    simpa only [norm_kernel] using abs_real_inner_le_norm x (kernel (x - y))
  · rw [min_eq_right (le_of_not_ge hxy), inner_kernel_difference_eq]
    simpa only [norm_kernel] using abs_real_inner_le_norm y (kernel (x - y))

/-- The singularity cancels with the norm difference in the difference of
powers. The estimate is valid even at x=y and when one radius is zero. -/
theorem abs_radialPowerKernel_le (k : ℕ) (x y : Plane) :
    |radialPowerKernel k x y| ≤
      (k : ℝ) * min ‖x‖ ‖y‖ * max ‖x‖ ‖y‖ ^ (k - 1) := by
  by_cases hxy : x = y
  · subst y
    simp only [radialPowerKernel, sub_self, kernel_zero, inner_zero_right, abs_zero]
    positivity
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpow : |‖x‖ ^ k - ‖y‖ ^ k| ≤
      ‖x - y‖ * (k : ℝ) * max ‖x‖ ‖y‖ ^ (k - 1) := by
    have h := abs_pow_sub_pow_le ‖x‖ ‖y‖ k
    rw [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)] at h
    exact h.trans (by gcongr; exact abs_norm_sub_norm_le x y)
  rw [radialPowerKernel_eq, abs_mul]
  calc
    _ ≤ (‖x - y‖ * (k : ℝ) * max ‖x‖ ‖y‖ ^ (k - 1)) *
        (min ‖x‖ ‖y‖ * ‖x - y‖⁻¹) :=
      mul_le_mul hpow (abs_inner_kernel_difference_le x y) (abs_nonneg _) (by positivity)
    _ = (‖x - y‖ * ‖x - y‖⁻¹) *
        ((k : ℝ) * min ‖x‖ ‖y‖ * max ‖x‖ ‖y‖ ^ (k - 1)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd.ne', one_mul]

/-- The exact source ν=24 radial kernel, including the symmetrization factor ν/2. -/
def radialTwentyFourKernel (x y : Plane) : ℝ := 12 * radialPowerKernel 22 x y

theorem radialTwentyFourKernel_eq (x y : Plane) :
    radialTwentyFourKernel x y =
      12 * inner ℝ (‖x‖ ^ 22 • x - ‖y‖ ^ 22 • y) (kernel (x - y)) := rfl

theorem abs_radialTwentyFourKernel_le (x y : Plane) :
    |radialTwentyFourKernel x y| ≤ 264 * min ‖x‖ ‖y‖ * max ‖x‖ ‖y‖ ^ 21 := by
  rw [radialTwentyFourKernel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have h := mul_le_mul_of_nonneg_left (abs_radialPowerKernel_le 22 x y)
    (by norm_num : (0 : ℝ) ≤ 12)
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at h
  exact h.trans_eq (by ring)

end EulerLean.Patch.HighMoment
