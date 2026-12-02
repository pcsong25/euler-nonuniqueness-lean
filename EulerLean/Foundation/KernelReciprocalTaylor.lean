import EulerLean.Foundation.KernelGradient

/-!
# Genuine reciprocal Taylor remainders for the off-patch kernel jets

Source PDF88, the quadratic remainder underlying (3.18). Exact algebra
subtracts the CONSTANT and LINEAR terms of reciprocal powers1,2,3. On the
actual half-distance ball, triangle inequalities give a positive pole
clearance before divisions and norm bounds. The resulting constants are
2,16,88, with one uniform88 bound for orders0,1,2.

These are actual complex-field identities and norm inequalities, proved
by kernel-checked field algebra and real inequalities. Together with the
physical K=I/conj(z) and the already proved directional derivative formulas,
they provide the quadratic displaced-source remainders for K, DK and D2K.
They do not assume a Taylor/Hessian bound or derivative of a convolution.
The later patch integral application must still prove genuine weighted
integrabilities, actual affine cancellation and any derivative-under-the-
integral identification. No global principal-value formula or omission of
the physical origin Dirac term is asserted; this leaf is guarded away
from the pole. No dynamic graph difference or full Lemma3.4 is claimed.
-/

noncomputable section
namespace EulerLean.KernelReciprocalTaylor
open Set

theorem inv_remainder {a b : ℂ} (ha : a ≠ 0) (hab : a-b ≠ 0) :
    1/(a-b)-1/a-b/a^2 = b^2/(a^2*(a-b)) := by
  field_simp
  ring

theorem inv_sq_remainder {a b : ℂ} (ha : a ≠ 0) (hab : a-b ≠ 0) :
    1/(a-b)^2-1/a^2-2*b/a^3 = b^2*(3*a-2*b)/(a^3*(a-b)^2) := by
  field_simp
  ring

theorem inv_cube_remainder {a b : ℂ} (ha : a ≠ 0) (hab : a-b ≠ 0) :
    1/(a-b)^3-1/a^3-3*b/a^4 = b^2*(6*a^2-8*a*b+3*b^2)/(a^4*(a-b)^3) := by
  field_simp
  ring

theorem half_distance_lower {a b : ℂ} {D : ℝ} (hD : 0 < D) (ha : ‖a‖=D) (hb : ‖b‖≤D/2) :
    a ≠ 0 ∧ a-b ≠ 0 ∧ D/2 ≤ ‖a-b‖ := by
  have hlower : D/2 ≤ ‖a-b‖ := by
    have hh := norm_sub_norm_le a b
    rw [ha] at hh
    linarith
  exact ⟨norm_pos_iff.mp (ha ▸ hD),norm_pos_iff.mp ((half_pos hD).trans_le hlower),hlower⟩

theorem norm_inv_remainder_le {a b : ℂ} {D : ℝ} (hD : 0 < D) (ha : ‖a‖=D) (hb : ‖b‖≤D/2) :
    ‖1/(a-b)-1/a-b/a^2‖ ≤ 2*‖b‖^2/D^3 := by
  obtain ⟨ha0,hab,hlower⟩ := half_distance_lower hD ha hb
  rw [inv_remainder ha0 hab]
  simp only [norm_div,norm_pow,norm_mul,ha]
  calc
    _ ≤ ‖b‖^2/(D^2*(D/2)) := div_le_div_of_nonneg_left (sq_nonneg ‖b‖)
      (by positivity) (mul_le_mul_of_nonneg_left hlower (sq_nonneg D))
    _ = _ := by field_simp

theorem norm_inv_sq_remainder_le {a b : ℂ} {D : ℝ} (hD : 0 < D) (ha : ‖a‖=D) (hb : ‖b‖≤D/2) :
    ‖1/(a-b)^2-1/a^2-2*b/a^3‖ ≤ 16*‖b‖^2/D^4 := by
  obtain ⟨ha0,hab,hlower⟩ := half_distance_lower hD ha hb
  have hpoly : ‖3*a-2*b‖ ≤ 4*D := by
    have hh := norm_sub_le (3*a) (2*b)
    norm_num [norm_mul,ha] at hh
    linarith
  rw [inv_sq_remainder ha0 hab]
  simp only [norm_div,norm_pow,norm_mul,ha]
  have hden : D^3*(D/2)^2 ≤ D^3*‖a-b‖^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hD).le hlower 2) (by positivity)
  calc
    _ ≤ (‖b‖^2*(4*D))/(D^3*(D/2)^2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpoly (sq_nonneg ‖b‖)) (by positivity) hden
    _ = _ := by field_simp; ring

theorem norm_inv_cube_remainder_le {a b : ℂ} {D : ℝ} (hD : 0 < D) (ha : ‖a‖=D) (hb : ‖b‖≤D/2) :
    ‖1/(a-b)^3-1/a^3-3*b/a^4‖ ≤ 88*‖b‖^2/D^5 := by
  obtain ⟨ha0,hab,hlower⟩ := half_distance_lower hD ha hb
  have hpoly : ‖6*a^2-8*a*b+3*b^2‖ ≤ 11*D^2 := by
    have hh := norm_add_le (6*a^2-8*a*b) (3*b^2)
    have hh' := norm_sub_le (6*a^2) (8*a*b)
    norm_num [norm_mul,norm_pow,ha] at hh hh'
    apply (hh.trans (add_le_add hh' le_rfl)).trans
    nlinarith [pow_le_pow_left₀ (norm_nonneg b) hb 2,
      mul_le_mul_of_nonneg_left hb hD.le]
  rw [inv_cube_remainder ha0 hab]
  simp only [norm_div,norm_pow,norm_mul,ha]
  have hden : D^4*(D/2)^3 ≤ D^4*‖a-b‖^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hD).le hlower 3) (by positivity)
  calc
    _ ≤ (‖b‖^2*(11*D^2))/(D^4*(D/2)^3) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpoly (sq_nonneg ‖b‖)) (by positivity) hden
    _ = _ := by field_simp; ring

theorem norm_inv_pow_remainder_le {a b : ℂ} {D : ℝ} (n : ℕ) (hn : n ≤ 2)
    (hD : 0 < D) (ha : ‖a‖=D) (hb : ‖b‖≤D/2) :
    ‖1/(a-b)^(n+1)-1/a^(n+1)-(n+1 : ℂ)*b/a^(n+2)‖ ≤ 88*‖b‖^2/D^(n+3) := by
  interval_cases n
  · calc
      _ ≤ 2*‖b‖^2/D^3 := by simpa using norm_inv_remainder_le hD ha hb
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 88) (sq_nonneg ‖b‖)) (by positivity)
  · calc
      _ ≤ 16*‖b‖^2/D^4 := by
        convert! norm_inv_sq_remainder_le hD ha hb using 1
        norm_num
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 88) (sq_nonneg ‖b‖)) (by positivity)
  · convert! norm_inv_cube_remainder_le hD ha hb using 1
    norm_num

end EulerLean.KernelReciprocalTaylor
