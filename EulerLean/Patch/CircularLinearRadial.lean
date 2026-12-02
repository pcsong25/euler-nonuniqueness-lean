import EulerLean.Patch.RegularLogSeriesVelocity

/-!
# Actual first-order circular kernel and the source radial multiplier

Source PDF p.83. The true L0 and regular-log angular integrals were computed
in `RegularLogSeriesVelocity`. For an actual high-mode graph their combined
kernel, de-rotated by exp(-i theta) and with the circular normal correction
-epsilon*r_theta, is exactly the reconstructed source multiplier
-I*epsilon*(m-sign(m)). Every Fourier series is proved summable before the
scalar sums are multiplied or subtracted. The angular derivative is genuine.

The normal correction has its separately proved geometric origin in (7.13).
This identifies the explicit first-order kernel functional. It does not
assert a Frechet derivative of the complete singular contour map, construct
a contour evolution or assume the nonlinear remainder equation.
-/

noncomputable section
namespace EulerLean.Patch.CircularLinearRadial
open CircularMultiplier FourierAngularDerivative CircularLogSeriesVelocity
open LogKernelConvolution

theorem sign_shift {m : ℤ} (hm : 2 ≤ |(m : ℝ)|) : (m + 1).sign = m.sign := by
  rcases le_or_gt 0 m with h | h
  · have hp : 0 < m := by
      have ha : |(m : ℝ)| = m := abs_of_nonneg (by exact_mod_cast h)
      rw [ha] at hm
      exact_mod_cast (by linarith only [hm] : (0 : ℝ) < m)
    rw [Int.sign_eq_one_of_pos hp, Int.sign_eq_one_of_pos (by omega)]
  · have hn : m + 1 < 0 := by
      have ha : |(m : ℝ)| = -(m : ℝ) := abs_of_neg (by exact_mod_cast h)
      rw [ha] at hm
      exact_mod_cast (by linarith only [hm] : (m : ℝ) + 1 < 0)
    rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg hn]

theorem norm_frequency_le (ε : ℝ) (m : ℤ) : ‖frequency ε m‖ ≤ |ε| * (1 + |(m : ℝ)|) := by
  have hs : |(m.sign : ℝ)| ≤ 1 := by
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [Int.sign_eq_neg_one_of_neg hm]; norm_num
    · norm_num
    · rw [Int.sign_eq_one_of_pos hm]; norm_num
  have ha : |(m : ℝ) - (m.sign : ℝ)| ≤ 1 + |(m : ℝ)| := by
    have hh := abs_sub (m : ℝ) (m.sign : ℝ)
    linarith only [hh, hs]
  calc
    ‖frequency ε m‖ = |ε| * ‖(((m : ℝ) - (m.sign : ℝ) : ℝ) : ℂ)‖ := by
      simp only [frequency, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using ha) (abs_nonneg ε)

theorem summable_norm_diagonal {f : ℤ → ℂ}
    (hf : Summable (fun m => ‖f m‖)) (hdf : Summable (fun m : ℤ => |(m : ℝ)| * ‖f m‖)) (ε : ℝ) :
    Summable (fun m => ‖diagonal ε f m‖) := by
  apply ((summable_normBudget hf hdf).mul_left |ε|).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro m
  simpa only [diagonal, norm_mul, normBudget, mul_assoc] using
    mul_le_mul_of_nonneg_right (norm_frequency_le ε m) (norm_nonneg (f m))

def radialFirstOrder (ε : ℝ) (f : ℤ → ℂ) (θ : ℝ) : ℂ :=
  boundaryMode (-1) θ * RegularLogSeriesVelocity.totalVelocity ε f θ - (ε : ℂ) * deriv (angular f) θ

theorem actual_first_order_kernel {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hlow : ∀ m : ℤ, |(m : ℝ)| < 2 → f m = 0) (ε θ : ℝ) :
    radialFirstOrder ε f θ = angular (diagonal ε f) θ := by
  have hc := summability_of_weighted hρ hf
  have hd := summable_norm_diagonal hc.1 hc.2 ε
  have hfminus : f (-1) = 0 := hlow (-1) (by norm_num)
  have hv := (RegularLogSeriesVelocity.combined_first_order_kernel hρ hf ε θ).2.2
  have hv' : RegularLogSeriesVelocity.totalVelocity ε f θ =
      (∑' m, velocityTerm ε f m θ) - Complex.I * (ε : ℂ) * f (-1) := by
    simpa only [velocityTerm, boundaryMode, Int.cast_add, Int.cast_one] using hv
  have hvelsum := (hasSum_velocity hc.1 hc.2 ε θ).summable
  have hdsum := (hasSum_modes (summable_derivativeCoefficients hc.2) θ).summable
  rw [radialFirstOrder, hv', hfminus, mul_zero, sub_zero,
    ← hvelsum.tsum_mul_left, (hasDerivAt_angular hc.1 hc.2 θ).deriv,
    (hasSum_modes (summable_derivativeCoefficients hc.2) θ).tsum_eq.symm,
    ← hdsum.tsum_mul_left,
    ← (hvelsum.mul_left (boundaryMode (-1) θ)).tsum_sub (hdsum.mul_left (ε : ℂ)),
    (hasSum_modes hd θ).tsum_eq.symm]
  apply tsum_congr
  intro m
  by_cases hm : |(m : ℝ)| < 2
  · simp only [velocityTerm, hlow m hm, derivativeCoefficients, diagonal, mul_zero, zero_mul, sub_self]
  · have hs := sign_shift (le_of_not_gt hm)
    have he : boundaryMode (-1) θ * boundaryMode (m + 1) θ = boundaryMode m θ := by
      unfold boundaryMode
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold velocityTerm derivativeCoefficients diagonal frequency
    rw [hs]
    simp only [Complex.ofReal_intCast]
    calc
      _ = Complex.I * (ε : ℂ) * (m.sign : ℂ) * f m *
          (boundaryMode (-1) θ * boundaryMode (m + 1) θ) -
            (ε : ℂ) * (Complex.I * (m : ℂ) * f m * boundaryMode m θ) := by ring
      _ = _ := by rw [he]; ring

end EulerLean.Patch.CircularLinearRadial
