import EulerLean.Patch.CircularLinearRadial

/-!
# All low modes in the actual first-order circular kernel

Source PDF p.83. The actual radial first-order kernel is identified for
EVERY coefficient, including the selected low-mode correction of a real
radial graph. The shifted sign differs from sign(m) only at -1 and0.
The actual regular-log term cancels the -1 contribution; the remaining
constant is I*epsilon*f(0). Its real part vanishes for a real graph.

Actual summability precedes all infinite-sum subtraction and finite-mode
corrections. This identifies the explicit first-order kernel functional;
it is not a Frechet derivative of the complete contour evolution.
-/

noncomputable section
namespace EulerLean.Patch.CircularLinearReality
open Complex CircularMultiplier FourierAngularDerivative CircularLogSeriesVelocity
open LogKernelConvolution CircularLinearRadial

theorem sign_shift_of_ne {m : ℤ} (hm : m ≠ -1) (hz : m ≠ 0) :
    (m + 1).sign = m.sign := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by omega)]

theorem boundaryMode_cancel_shift (m : ℤ) (θ : ℝ) :
    boundaryMode (-1) θ * boundaryMode (m + 1) θ = boundaryMode m θ := by
  unfold boundaryMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem term_with_low_corrections (ε : ℝ) (f : ℤ → ℂ) (θ : ℝ) (m : ℤ) :
    boundaryMode (-1) θ * velocityTerm ε f m θ -
      (ε : ℂ) * (derivativeCoefficients f m * boundaryMode m θ) =
      diagonal ε f m * boundaryMode m θ +
        (Pi.single (-1 : ℤ) (Complex.I * (ε : ℂ) * f (-1) * boundaryMode (-1) θ) : ℤ → ℂ) m +
        (Pi.single (0 : ℤ) (Complex.I * (ε : ℂ) * f 0) : ℤ → ℂ) m := by
  classical
  have he : boundaryMode (-1) θ * velocityTerm ε f m θ -
      (ε : ℂ) * (derivativeCoefficients f m * boundaryMode m θ) =
      Complex.I * (ε : ℂ) * (((m + 1).sign : ℂ) - (m : ℂ)) * f m * boundaryMode m θ := by
    unfold velocityTerm derivativeCoefficients
    calc
      _ = Complex.I * (ε : ℂ) * ((m + 1).sign : ℂ) * f m *
          (boundaryMode (-1) θ * boundaryMode (m + 1) θ) -
            (ε : ℂ) * (Complex.I * (m : ℂ) * f m * boundaryMode m θ) := by
        simp only [Complex.ofReal_intCast]
        ring
      _ = _ := by rw [boundaryMode_cancel_shift]; ring
  rw [he]
  by_cases hm : m = -1
  · subst m
    norm_num [diagonal, frequency]
  by_cases hz : m = 0
  · subst m
    norm_num [diagonal, frequency, boundaryMode]
  · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hz, sign_shift_of_ne hm hz]
    simp only [add_zero, diagonal, frequency, Complex.ofReal_intCast]
    ring

theorem actual_first_order_kernel_all {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (ε θ : ℝ) :
    radialFirstOrder ε f θ = angular (diagonal ε f) θ + Complex.I * (ε : ℂ) * f 0 := by
  classical
  have hc := summability_of_weighted hρ hf
  have hd := summable_norm_diagonal hc.1 hc.2 ε
  have hv := (RegularLogSeriesVelocity.combined_first_order_kernel hρ hf ε θ).2.2
  have hv' : RegularLogSeriesVelocity.totalVelocity ε f θ =
      (∑' m, velocityTerm ε f m θ) - Complex.I * (ε : ℂ) * f (-1) := by
    simpa only [velocityTerm, boundaryMode, Int.cast_add, Int.cast_one] using hv
  have hvel := (hasSum_velocity hc.1 hc.2 ε θ).summable
  have hder := (hasSum_modes (summable_derivativeCoefficients hc.2) θ).summable
  have hdiag := (hasSum_modes hd θ).summable
  have hminus : Summable (Pi.single (-1 : ℤ)
      (Complex.I * (ε : ℂ) * f (-1) * boundaryMode (-1) θ) : ℤ → ℂ) := by
    change Summable (fun m : ℤ => (Pi.single (-1 : ℤ)
      (Complex.I * (ε : ℂ) * f (-1) * boundaryMode (-1) θ) : ℤ → ℂ) m)
    simpa only [Pi.single_apply] using
      (hasSum_ite_eq (-1 : ℤ) (Complex.I * (ε : ℂ) * f (-1) * boundaryMode (-1) θ)).summable
  have hzero : Summable (Pi.single (0 : ℤ) (Complex.I * (ε : ℂ) * f 0) : ℤ → ℂ) := by
    change Summable (fun m : ℤ => (Pi.single (0 : ℤ) (Complex.I * (ε : ℂ) * f 0) : ℤ → ℂ) m)
    simpa only [Pi.single_apply] using (hasSum_ite_eq (0 : ℤ) (Complex.I * (ε : ℂ) * f 0)).summable
  calc
    _ = (∑' m : ℤ, (boundaryMode (-1) θ * velocityTerm ε f m θ -
          (ε : ℂ) * (derivativeCoefficients f m * boundaryMode m θ))) -
        boundaryMode (-1) θ * (Complex.I * (ε : ℂ) * f (-1)) := by
      rw [(hvel.mul_left (boundaryMode (-1) θ)).tsum_sub (hder.mul_left (ε : ℂ)),
        hvel.tsum_mul_left, hder.tsum_mul_left,
        (hasSum_modes (summable_derivativeCoefficients hc.2) θ).tsum_eq,
        radialFirstOrder, hv', (hasDerivAt_angular hc.1 hc.2 θ).deriv]
      ring
    _ = (∑' m, diagonal ε f m * boundaryMode m θ) +
          (Complex.I * (ε : ℂ) * f (-1) * boundaryMode (-1) θ) +
          (Complex.I * (ε : ℂ) * f 0) -
          boundaryMode (-1) θ * (Complex.I * (ε : ℂ) * f (-1)) := by
      simp_rw [term_with_low_corrections]
      rw [(hdiag.add hminus).tsum_add hzero, hdiag.tsum_add hminus]
      simp only [Pi.single_apply, tsum_ite_eq]
    _ = _ := by rw [(hasSum_modes hd θ).tsum_eq]; ring

theorem actual_radial_real_part {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hreal : ∀ m, f (-m) = star (f m)) (ε θ : ℝ) :
    (radialFirstOrder ε f θ).re = (angular (diagonal ε f) θ).re := by
  have h0 : (f 0).im = 0 := Complex.conj_eq_iff_im.mp (by simpa using (hreal 0).symm)
  rw [actual_first_order_kernel_all hρ hf ε θ]
  simp [Complex.mul_re, Complex.mul_im, h0]

end EulerLean.Patch.CircularLinearReality
