import EulerLean.Vortex.IntrinsicDynamics
import EulerLean.Vortex.Reconstruction
import EulerLean.Vortex.AngleLift

/-!
# Actual angular velocities of the isolated vortices

Source: equation (2.7), PDF page 13. These identities are derived from the
kernel velocities through `Im(z'/z)` and `Im(w'/w)`. They do not identify
differences of principal arguments with globally lifted angles.
-/

noncomputable section

open Filter
open scoped Topology

namespace EulerLean.Vortex.Orientation

open Intrinsic

/-- The angular part of one kernel interaction, before any denominator cancellation. -/
theorem kernel_div_im (u z : Plane) :
    (kernel u / z).im = (u.re * z.re + u.im * z.im) /
      (Complex.normSq u * Complex.normSq z) := by
  rw [Complex.div_im]
  simp only [kernel_re, kernel_im, normSq_eq_coordinates,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem self_kernel_div_im {z : Plane} (hz : z ≠ 0) :
    (kernel z / z).im = 1 / Complex.normSq z := by
  rw [kernel_div_im]
  have hnum : z.re * z.re + z.im * z.im = Complex.normSq z := by
    rw [Complex.normSq_apply]
  rw [hnum]
  have hz0 := ne_of_gt (Complex.normSq_pos.mpr hz)
  field_simp

theorem doubled_self_kernel_div_im {z : Plane} (hz : z ≠ 0) :
    (kernel (2 * z) / z).im = 1 / (2 * Complex.normSq z) := by
  have htwo : kernel (2 * z) = (1 / 2 : ℝ) • kernel z := by
    simpa using kernel_real_dilation 2 z
  rw [htwo, Complex.real_smul, mul_div_assoc, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, self_kernel_div_im hz]
  ring

theorem cross_minus_numerator (z w : Plane) :
    (z - w).re * z.re + (z - w).im * z.im = Complex.normSq z - B z w / 2 := by
  simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply, B,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem cross_plus_numerator (z w : Plane) :
    (z + w).re * z.re + (z + w).im * z.im = Complex.normSq z + B z w / 2 := by
  simp only [Complex.add_re, Complex.add_im, Complex.normSq_apply, B,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem B_swap (z w : Plane) : B w z = B z w := by
  simp only [B, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The individual positive angular velocity with the source self/cross signs. -/
theorem positive_angular_raw {z w : Plane} (hz : z ≠ 0) :
    (positiveVelocity z w / z).im = 1 / (2 * Complex.normSq z) -
      (Complex.normSq z - B z w / 2) / (Complex.normSq z * Complex.normSq (z - w)) -
      (Complex.normSq z + B z w / 2) / (Complex.normSq z * Complex.normSq (z + w)) := by
  rw [positiveVelocity, sub_div, sub_div, Complex.sub_im, Complex.sub_im,
    doubled_self_kernel_div_im hz, kernel_div_im, kernel_div_im,
    cross_minus_numerator, cross_plus_numerator]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The individual negative angular velocity with the source self/cross signs. -/
theorem negative_angular_raw {z w : Plane} (hw : w ≠ 0) :
    (negativeVelocity z w / w).im = -1 / (2 * Complex.normSq w) +
      (Complex.normSq w - B z w / 2) / (Complex.normSq w * Complex.normSq (z - w)) +
      (Complex.normSq w + B z w / 2) / (Complex.normSq w * Complex.normSq (z + w)) := by
  rw [negativeVelocity, add_div, add_div, neg_div, Complex.add_im, Complex.add_im,
    Complex.neg_im, doubled_self_kernel_div_im hw, kernel_div_im, kernel_div_im,
    cross_minus_numerator, cross_plus_numerator, B_swap]
  have hm : w - z = -(z - w) := by ring
  rw [hm, Complex.normSq_neg, add_comm w z]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact mean angular velocity in (2.7), with B/R = cos φ. -/
theorem mean_angular_velocity_eq {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    ((positiveVelocity z w / z).im + (negativeVelocity z w / w).im) / 2 =
      -A z w / R z w ^ 2 - 2 * A z w * B z w ^ 2 / (R z w ^ 2 * Delta z w) := by
  have hz0 := ne_of_gt (Complex.normSq_pos.mpr hz)
  have hw0 := ne_of_gt (Complex.normSq_pos.mpr hw)
  have hm0 : S z w - B z w ≠ 0 := by
    rw [← normSq_sub_eq_S_sub_B]
    exact ne_of_gt (Complex.normSq_pos.mpr hm)
  have hp0 : S z w + B z w ≠ 0 := by
    rw [← normSq_add_eq_S_add_B]
    exact ne_of_gt (Complex.normSq_pos.mpr hp)
  rw [positive_angular_raw hz, negative_angular_raw hw, R_sq,
    ← normSq_sub_mul_normSq_add, normSq_sub_eq_S_sub_B, normSq_add_eq_S_add_B]
  unfold A S at *
  field_simp
  ring

/-- The exact relative angular velocity in (2.7), with C/R = sin φ. -/
theorem relative_angular_velocity_eq {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) :
    (positiveVelocity z w / z).im - (negativeVelocity z w / w).im =
      2 * S z w * (A z w ^ 2 - C z w ^ 2) / (R z w ^ 2 * Delta z w) := by
  have hz0 := ne_of_gt (Complex.normSq_pos.mpr hz)
  have hw0 := ne_of_gt (Complex.normSq_pos.mpr hw)
  have hm0 : S z w - B z w ≠ 0 := by
    rw [← normSq_sub_eq_S_sub_B]
    exact ne_of_gt (Complex.normSq_pos.mpr hm)
  have hp0 : S z w + B z w ≠ 0 := by
    rw [← normSq_add_eq_S_add_B]
    exact ne_of_gt (Complex.normSq_pos.mpr hp)
  have hC : C z w ^ 2 = 4 * Complex.normSq z * Complex.normSq w - B z w ^ 2 := by
    rw [← R_sq]
    have := B_sq_add_C_sq z w
    linarith
  rw [positive_angular_raw hz, negative_angular_raw hw, hC, R_sq,
    ← normSq_sub_mul_normSq_add, normSq_sub_eq_S_sub_B, normSq_add_eq_S_add_B]
  unfold A S at *
  field_simp
  ring

/-- The mean angular velocity on the reconstructed reference shape is −1/A. -/
theorem mean_angular_velocity_reference (a θ : ℝ) (ha : 0 < a) :
    let z := Reconstruction.positive a a (Real.pi / 2) θ
    let w := Reconstruction.negative a a (Real.pi / 2) θ
    ((positiveVelocity z w / z).im + (negativeVelocity z w / w).im) / 2 = -1 / a := by
  dsimp
  have hcf := Reconstruction.reconstruction_collision_free a a (Real.pi / 2) θ ha ha
  rw [mean_angular_velocity_eq hcf.1 hcf.2.1 hcf.2.2.1 hcf.2.2.2,
    Reconstruction.intrinsic_A _ _ _ _ ha ha, Reconstruction.intrinsic_R _ _ _ _ ha ha,
    Reconstruction.intrinsic_B _ _ _ _ ha ha, Real.cos_pi_div_two]
  norm_num
  have ha0 := ne_of_gt ha
  field_simp

theorem mean_angular_velocity_unit_reference (θ : ℝ) :
    let z := Reconstruction.positive 1 1 (Real.pi / 2) θ
    let w := Reconstruction.negative 1 1 (Real.pi / 2) θ
    ((positiveVelocity z w / z).im + (negativeVelocity z w / w).im) / 2 = -1 := by
  simpa using mean_angular_velocity_reference 1 θ (by norm_num)

/-- The actual mean-angle equation wherever both normalized local lifts avoid the cut. -/
theorem hasDerivAt_mean_lift {z w : ℝ → Plane} {t₀ t α₀ β₀ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hzbase : z t₀ ≠ 0) (hwbase : w t₀ ≠ 0)
    (hzslit : z t / z t₀ ∈ Complex.slitPlane) (hwslit : w t / w t₀ ∈ Complex.slitPlane)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0) :
    HasDerivAt (fun s => (AngleLift.lift z t₀ α₀ s + AngleLift.lift w t₀ β₀ s) / 2)
      (-A (z t) (w t) / R (z t) (w t) ^ 2 -
        2 * A (z t) (w t) * B (z t) (w t) ^ 2 /
          (R (z t) (w t) ^ 2 * Delta (z t) (w t))) t := by
  have hα := AngleLift.hasDerivAt_lift (α₀ := α₀) hz hzbase hzslit
  have hβ := AngleLift.hasDerivAt_lift (α₀ := β₀) hw hwbase hwslit
  exact ((hα.add hβ).div_const 2).congr_deriv (mean_angular_velocity_eq hz0 hw0 hm hp)

/-- The actual relative-angle equation on the same local lifted-angle chart. -/
theorem hasDerivAt_relative_lift {z w : ℝ → Plane} {t₀ t α₀ β₀ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hzbase : z t₀ ≠ 0) (hwbase : w t₀ ≠ 0)
    (hzslit : z t / z t₀ ∈ Complex.slitPlane) (hwslit : w t / w t₀ ∈ Complex.slitPlane)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0) :
    HasDerivAt (fun s => AngleLift.lift z t₀ α₀ s - AngleLift.lift w t₀ β₀ s)
      (2 * S (z t) (w t) * (A (z t) (w t) ^ 2 - C (z t) (w t) ^ 2) /
        (R (z t) (w t) ^ 2 * Delta (z t) (w t))) t := by
  have hα := AngleLift.hasDerivAt_lift (α₀ := α₀) hz hzbase hzslit
  have hβ := AngleLift.hasDerivAt_lift (α₀ := β₀) hw hwbase hwslit
  exact (hα.sub hβ).congr_deriv (relative_angular_velocity_eq hz0 hw0 hm hp)

/-- Both angular equations hold on one actual neighborhood of a collision-free initial state. -/
theorem eventually_lifted_angle_rates {z w : ℝ → Plane} {t₀ α₀ β₀ : ℝ}
    (hz : ∀ᶠ t in 𝓝 t₀, HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : ∀ᶠ t in 𝓝 t₀, HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t₀ ≠ 0) (hw0 : w t₀ ≠ 0)
    (hm : z t₀ - w t₀ ≠ 0) (hp : z t₀ + w t₀ ≠ 0) :
    ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (fun s => (AngleLift.lift z t₀ α₀ s + AngleLift.lift w t₀ β₀ s) / 2)
        (-A (z t) (w t) / R (z t) (w t) ^ 2 -
          2 * A (z t) (w t) * B (z t) (w t) ^ 2 /
            (R (z t) (w t) ^ 2 * Delta (z t) (w t))) t ∧
      HasDerivAt (fun s => AngleLift.lift z t₀ α₀ s - AngleLift.lift w t₀ β₀ s)
        (2 * S (z t) (w t) * (A (z t) (w t) ^ 2 - C (z t) (w t) ^ 2) /
          (R (z t) (w t) ^ 2 * Delta (z t) (w t))) t := by
  have hzc := hz.self_of_nhds.continuousAt
  have hwc := hw.self_of_nhds.continuousAt
  have hα := AngleLift.eventually_hasDerivAt_lift (α₀ := α₀) hzc hz0 hz
  have hβ := AngleLift.eventually_hasDerivAt_lift (α₀ := β₀) hwc hw0 hw
  filter_upwards [hα, hβ, hzc.eventually_ne hz0, hwc.eventually_ne hw0,
    (hzc.sub hwc).eventually_ne hm, (hzc.add hwc).eventually_ne hp] with t htα htβ htz htw htm htp
  exact ⟨((htα.add htβ).div_const 2).congr_deriv (mean_angular_velocity_eq htz htw htm htp),
    (htα.sub htβ).congr_deriv (relative_angular_velocity_eq htz htw htm htp)⟩

/-- At the unit reconstructed reference, the genuine lifted mean angle has derivative −1. -/
theorem hasDerivAt_mean_unit_reference {z w : ℝ → Plane} {t₀ θ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t₀) (w t₀)) t₀)
    (hw : HasDerivAt w (negativeVelocity (z t₀) (w t₀)) t₀)
    (hzin : z t₀ = Reconstruction.positive 1 1 (Real.pi / 2) θ)
    (hwin : w t₀ = Reconstruction.negative 1 1 (Real.pi / 2) θ) :
    HasDerivAt (fun s =>
      (AngleLift.lift z t₀ (θ + Real.pi / 4) s + AngleLift.lift w t₀ (θ - Real.pi / 4) s) / 2)
      (-1) t₀ := by
  have hcf := Reconstruction.reconstruction_collision_free 1 1 (Real.pi / 2) θ
    (by norm_num) (by norm_num)
  have hz0 : z t₀ ≠ 0 := by rw [hzin]; exact hcf.1
  have hw0 : w t₀ ≠ 0 := by rw [hwin]; exact hcf.2.1
  have hα := AngleLift.hasDerivAt_lift_at_base (α₀ := θ + Real.pi / 4) hz hz0
  have hβ := AngleLift.hasDerivAt_lift_at_base (α₀ := θ - Real.pi / 4) hw hw0
  apply ((hα.add hβ).div_const 2).congr_deriv
  rw [hzin, hwin]
  exact mean_angular_velocity_unit_reference θ

end EulerLean.Vortex.Orientation
