import EulerLean.Vortex.Intrinsic
import EulerLean.Vortex.Conservation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Actual four-vortex dynamics of the signed intrinsic pairings

Source: Section 2.1, equations (2.1)–(2.7), PDF pp. 11–13.
The signed pairings are `B = 2 Re(z conjugate(w))` and
`C = 2 Im(z conjugate(w))`. Their derivative identities below use the actual
isolated vortex velocities, not assumed reduced shape equations or principal angles.
-/

noncomputable section

namespace EulerLean.Vortex.Intrinsic

/-- The actual product-rule derivative of `z conjugate(w)` under the isolated ODE. -/
def crossVelocity (z w : Plane) : Plane :=
  positiveVelocity z w * star w + z * star (negativeVelocity z w)

/-- Real component before cancelling nonzero geometric denominators. -/
theorem crossVelocity_re_raw (z w : Plane) :
    (crossVelocity z w).re =
      -(C z w / 4) * (1 / Complex.normSq z + 1 / Complex.normSq w) +
        C z w / Complex.normSq (z - w) + C z w / Complex.normSq (z + w) := by
  have hz2 : kernel (2 * z) = (2⁻¹ : ℝ) • kernel z := by
    simpa using kernel_real_dilation 2 z
  have hw2 : kernel (2 * w) = (2⁻¹ : ℝ) • kernel w := by
    simpa using kernel_real_dilation 2 w
  have hminus : w - z = -(z - w) := by abel
  have hplus : w + z = z + w := add_comm _ _
  unfold crossVelocity positiveVelocity negativeVelocity
  rw [hz2, hw2, hminus, hplus, kernel_neg]
  simp only [C, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.smul_re, Complex.smul_im, kernel, perp_re, perp_im, smul_eq_mul]
  ring

/-- Imaginary component before using cross-collision freedom. -/
theorem crossVelocity_im_raw (z w : Plane) :
    (crossVelocity z w).im =
      B z w / 4 * (1 / Complex.normSq z + 1 / Complex.normSq w) +
        Complex.normSq (z - w) / Complex.normSq (z - w) -
        Complex.normSq (z + w) / Complex.normSq (z + w) := by
  have hz2 : kernel (2 * z) = (2⁻¹ : ℝ) • kernel z := by
    simpa using kernel_real_dilation 2 z
  have hw2 : kernel (2 * w) = (2⁻¹ : ℝ) • kernel w := by
    simpa using kernel_real_dilation 2 w
  have hminus : w - z = -(z - w) := by abel
  have hplus : w + z = z + w := add_comm _ _
  unfold crossVelocity positiveVelocity negativeVelocity
  rw [hz2, hw2, hminus, hplus, kernel_neg]
  simp only [B, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.smul_re, Complex.smul_im, kernel, perp_re, perp_im, smul_eq_mul,
    Complex.normSq_apply]
  ring

/-- The same-sign self-interaction denominators combine using `R² = 4|z|²|w|²`. -/
theorem reciprocal_normSq_sum {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0) :
    1 / Complex.normSq z + 1 / Complex.normSq w = 4 * S z w / R z w ^ 2 := by
  have hz0 := ne_of_gt (Complex.normSq_pos.mpr hz)
  have hw0 := ne_of_gt (Complex.normSq_pos.mpr hw)
  rw [R_sq]
  unfold S
  field_simp
  ring

/-- The opposite-sign denominators combine using the genuine interaction distances. -/
theorem reciprocal_cross_normSq_sum {z w : Plane}
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    1 / Complex.normSq (z - w) + 1 / Complex.normSq (z + w) =
      2 * S z w / Delta z w := by
  have hm0 := ne_of_gt (Complex.normSq_pos.mpr hm)
  have hp0 := ne_of_gt (Complex.normSq_pos.mpr hp)
  have hsum : Complex.normSq (z - w) + Complex.normSq (z + w) = 2 * S z w := by
    rw [normSq_sub_eq_S_sub_B, normSq_add_eq_S_add_B]
    ring
  rw [← normSq_sub_mul_normSq_add]
  field_simp
  linear_combination hsum

/-- The actual B rate, with self and cross contributions kept separate. -/
theorem B_rate_separated {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    2 * (crossVelocity z w).re =
      4 * S z w * C z w / Delta z w - 2 * S z w * C z w / R z w ^ 2 := by
  calc
    2 * (crossVelocity z w).re =
        2 * (-(C z w / 4) *
          (1 / Complex.normSq z + 1 / Complex.normSq w) +
          C z w * (1 / Complex.normSq (z - w) + 1 / Complex.normSq (z + w))) := by
      rw [crossVelocity_re_raw]
      ring
    _ = _ := by
      rw [reciprocal_normSq_sum hz hw, reciprocal_cross_normSq_sum hm hp]
      ring

/-- The actual B rate in the exact reduced rational form, without selecting an angle. -/
theorem B_rate {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    2 * (crossVelocity z w).re =
      2 * S z w * C z w * (2 * B z w ^ 2 - A z w ^ 2 + C z w ^ 2) /
        (R z w ^ 2 * Delta z w) := by
  rw [B_rate_separated hz hw hm hp]
  have hgeom : 2 * B z w ^ 2 - A z w ^ 2 + C z w ^ 2 =
      2 * R z w ^ 2 - Delta z w := by
    rw [← B_sq_add_C_sq, Delta_eq_A_sq_add_C_sq]
    ring
  rw [hgeom]
  have hR0 := ne_of_gt (R_pos hz hw)
  have hD0 := ne_of_gt (Delta_pos hm hp)
  field_simp
  ring

/-- The actual C rate: the opposite-sign contributions cancel exactly in this component. -/
theorem C_rate {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    2 * (crossVelocity z w).im = 2 * S z w * B z w / R z w ^ 2 := by
  have hm0 := ne_of_gt (Complex.normSq_pos.mpr hm)
  have hp0 := ne_of_gt (Complex.normSq_pos.mpr hp)
  rw [crossVelocity_im_raw, reciprocal_normSq_sum hz hw, div_self hm0, div_self hp0]
  ring

/-- Product-rule linkage to paths satisfying the actual complex vortex ODE. -/
theorem hasDerivAt_crossProduct {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t) :
    HasDerivAt (fun s => z s * star (w s)) (crossVelocity (z t) (w t)) t := by
  exact hz.mul hw.star

/-- The signed radial pairing has the reduced B derivative along the actual isolated ODE. -/
theorem hasDerivAt_B {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0) :
    HasDerivAt (fun s => B (z s) (w s))
      (2 * S (z t) (w t) * C (z t) (w t) *
        (2 * B (z t) (w t) ^ 2 - A (z t) (w t) ^ 2 + C (z t) (w t) ^ 2) /
        (R (z t) (w t) ^ 2 * Delta (z t) (w t))) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_crossProduct hz hw)
  have hB := hre.const_mul 2
  exact hB.congr_deriv (B_rate hz0 hw0 hm hp)

/-- The signed oriented pairing has the reduced C derivative along the actual isolated ODE. -/
theorem hasDerivAt_C {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0) :
    HasDerivAt (fun s => C (z s) (w s))
      (2 * S (z t) (w t) * B (z t) (w t) / R (z t) (w t) ^ 2) t := by
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_crossProduct hz hw)
  have hC := him.const_mul 2
  exact hC.congr_deriv (C_rate hz0 hw0 hm hp)

end EulerLean.Vortex.Intrinsic
