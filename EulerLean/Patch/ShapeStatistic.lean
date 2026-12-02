import EulerLean.Vortex.ConfigurationField
import EulerLean.Vortex.ActualSaddle
import EulerLean.Vortex.LocalChart

/-!
# The actual permutation-invariant statistic of source Lemma6.9

Source PDF72–73, equations(6.19)–(6.20). The statistic is literally
|ActualSaddle.X|+|ActualSaddle.Y| on the normalized SAME-SIGN physical
half-differences (b0-b1)/(2d), (b2-b3)/(2d). Its equality to max(|U|,|V|)
is proved from the actual existing saddle coordinates. The angle-free
formula(6.19) uses the original intrinsic A=|z|^2-|w|^2 and R=2|z||w|;
its physical positive-branch guards are explicit, not inferred from a
totalized division at a zero axis.

Translations cancel exactly. Actual unit complex rotations preserve both
norms and the real inner product. The ORIGINAL circulation signs
(+1,+1,-1,-1), true permutation injectivity and finite label algebra show
that every sign-preserving permutation only negates either axis; the
absolute statistic is therefore unchanged. No invariant-statistic,
coordinate-invariance, permutation or finite amplification oracle is used.

This closes the literal formula/symmetry slice. Derivation of the numerical
source chart ranges and its uniform quantitative matching bound remains a
separate dependency; no Lipschitz constant or complete Lemma6.9 is claimed.
-/

noncomputable section
namespace EulerLean.Patch.ShapeStatistic
open Vortex Intrinsic Set Filter
open scoped Topology

def pairStatistic (z w : Plane) : ℝ := |ActualSaddle.X z w| + |ActualSaddle.Y z w|
def positiveAxis (d : ℝ) (b : Fin 4 → Plane) : Plane := (b 0-b 1)/((2*d : ℝ) : Plane)
def negativeAxis (d : ℝ) (b : Fin 4 → Plane) : Plane := (b 2-b 3)/((2*d : ℝ) : Plane)
def statistic (d : ℝ) (b : Fin 4 → Plane) : ℝ := pairStatistic (positiveAxis d b) (negativeAxis d b)

lemma abs_sum_eq_max (x y : ℝ) : |x|+|y| = max |x-y| |x+y| := by
  apply le_antisymm
  · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx,abs_of_nonneg hy]
      exact (le_abs_self (x+y)).trans (le_max_right _ _)
    · rw [abs_of_nonneg hx,abs_of_nonpos hy]
      simpa only [sub_eq_add_neg] using (le_abs_self (x-y)).trans (le_max_left |x-y| |x+y|)
    · rw [abs_of_nonpos hx,abs_of_nonneg hy]
      have hh := (neg_le_abs (x-y)).trans (le_max_left |x-y| |x+y|)
      linarith
    · rw [abs_of_nonpos hx,abs_of_nonpos hy]
      have hh := (neg_le_abs (x+y)).trans (le_max_right |x-y| |x+y|)
      linarith
  · exact max_le (abs_sub x y) (abs_add_le x y)

theorem pairStatistic_eq_max (z w : Plane) :
    pairStatistic z w = max |ActualSaddle.U z w| |ActualSaddle.V z w| :=
  abs_sum_eq_max _ _

theorem pairStatistic_polynomial (z w : Plane) :
    pairStatistic z w = |R z w-A z w|/Real.sqrt (A z w*R z w) +
      |B z w|/Real.sqrt (A z w*R z w) := by
  simp only [pairStatistic,ActualSaddle.X,ActualSaddle.Y,abs_div,abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)]

lemma B_eq_inner (z w : Plane) : B z w = 2*inner ℝ z w := by
  simp only [B,Complex.star_def,Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem pairStatistic_formula {z w : Plane} (hA : 0 < A z w) (hR : 0 < R z w) :
    pairStatistic z w = |R z w-A z w|/Real.sqrt (A z w*R z w) +
      Real.sqrt (R z w/A z w)*|inner ℝ z w|/(‖z‖*‖w‖) := by
  rw [pairStatistic_polynomial,sqrt_ratio_eq (A z w) (R z w) hA hR]
  have hd : Real.sqrt (A z w*R z w) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hA hR)).ne'
  have hz : ‖z‖ ≠ 0 := by intro he; simp only [R,he,mul_zero,zero_mul] at hR; exact (lt_irrefl 0) hR
  have hw : ‖w‖ ≠ 0 := by intro he; simp only [R,he,mul_zero] at hR; exact (lt_irrefl 0) hR
  rw [B_eq_inner,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold R
  field_simp

@[simp] theorem pairStatistic_neg_left (z w : Plane) : pairStatistic (-z) w = pairStatistic z w := by
  have ha : A (-z) w=A z w := by simp only [A,Complex.normSq_neg]
  have hr : R (-z) w=R z w := by simp only [R,norm_neg]
  have hb : B (-z) w= -B z w := by simp only [B,neg_mul,Complex.neg_re]; ring
  rw [pairStatistic_polynomial,pairStatistic_polynomial,ha,hr,hb,abs_neg]

@[simp] theorem pairStatistic_neg_right (z w : Plane) : pairStatistic z (-w) = pairStatistic z w := by
  have ha : A z (-w)=A z w := by simp only [A,Complex.normSq_neg]
  have hr : R z (-w)=R z w := by simp only [R,norm_neg]
  have hb : B z (-w)= -B z w := by simp only [B,star_neg,mul_neg,Complex.neg_re]
  rw [pairStatistic_polynomial,pairStatistic_polynomial,ha,hr,hb,abs_neg]

theorem pairStatistic_rotate {rot : Plane} (hrot : ‖rot‖=1) (z w : Plane) :
    pairStatistic (rot*z) (rot*w) = pairStatistic z w := by
  have hcross : (rot*z)*star (rot*w)=z*star w := by
    calc
      _ = (rot*star rot)*(z*star w) := by simp only [star_mul]; ring
      _ = _ := by
        rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hrot,one_pow,Complex.ofReal_one,one_mul]
  have ha : A (rot*z) (rot*w)=A z w := by simp only [A,Complex.normSq_eq_norm_sq,norm_mul,hrot,one_mul]
  have hr : R (rot*z) (rot*w)=R z w := by simp only [R,norm_mul,hrot,one_mul]
  have hb : B (rot*z) (rot*w)=B z w := by rw [B,hcross,B]
  rw [pairStatistic_polynomial,pairStatistic_polynomial,ha,hr,hb]

theorem translation_invariant (d : ℝ) (b : Fin 4 → Plane) (a : Plane) :
    statistic d (fun i ↦ a+b i)=statistic d b := by
  have hp : positiveAxis d (fun i ↦ a+b i)=positiveAxis d b := by unfold positiveAxis; congr 1; ring
  have hn : negativeAxis d (fun i ↦ a+b i)=negativeAxis d b := by unfold negativeAxis; congr 1; ring
  rw [statistic,hp,hn,statistic]

theorem rotation_invariant (d : ℝ) (b : Fin 4 → Plane) {rot : Plane} (hrot : ‖rot‖=1) :
    statistic d (fun i ↦ rot*b i)=statistic d b := by
  have hp : positiveAxis d (fun i ↦ rot*b i)=rot*positiveAxis d b := by unfold positiveAxis; ring
  have hn : negativeAxis d (fun i ↦ rot*b i)=rot*negativeAxis d b := by unfold negativeAxis; ring
  rw [statistic,hp,hn,pairStatistic_rotate hrot,statistic]

theorem statistic_eq_max (d : ℝ) (b : Fin 4 → Plane) : statistic d b =
    max |ActualSaddle.U (positiveAxis d b) (negativeAxis d b)|
      |ActualSaddle.V (positiveAxis d b) (negativeAxis d b)| := pairStatistic_eq_max _ _

theorem statistic_formula (d : ℝ) (b : Fin 4 → Plane)
    (hA : 0 < A (positiveAxis d b) (negativeAxis d b))
    (hR : 0 < R (positiveAxis d b) (negativeAxis d b)) :
    let z := positiveAxis d b
    let w := negativeAxis d b
    statistic d b = |R z w-A z w|/Real.sqrt (A z w*R z w) +
      Real.sqrt (R z w/A z w)*|inner ℝ z w|/(‖z‖*‖w‖) :=
  pairStatistic_formula hA hR

lemma strength_pos_iff (i : Fin 4) : ConfigurationField.strength i=1 ↔ i=0 ∨ i=1 := by
  fin_cases i <;> norm_num [ConfigurationField.strength]

lemma strength_neg_iff (i : Fin 4) : ConfigurationField.strength i= -1 ↔ i=2 ∨ i=3 := by
  fin_cases i <;> norm_num [ConfigurationField.strength] <;> decide

lemma same_sign_images (π : Equiv.Perm (Fin 4))
    (hπ : ∀ i, ConfigurationField.strength (π i)=ConfigurationField.strength i) :
    ((π 0=0 ∧ π 1=1) ∨ (π 0=1 ∧ π 1=0)) ∧
      ((π 2=2 ∧ π 3=3) ∨ (π 2=3 ∧ π 3=2)) := by
  have h0 : π 0=0 ∨ π 0=1 := (strength_pos_iff _).mp (by simpa [ConfigurationField.strength] using hπ 0)
  have h1 : π 1=0 ∨ π 1=1 := (strength_pos_iff _).mp (by simpa [ConfigurationField.strength] using hπ 1)
  have h2 : π 2=2 ∨ π 2=3 := (strength_neg_iff _).mp (by simpa [ConfigurationField.strength] using hπ 2)
  have h3 : π 3=2 ∨ π 3=3 := (strength_neg_iff _).mp (by simpa [ConfigurationField.strength] using hπ 3)
  constructor
  · have hi : π 0 ≠ π 1 := π.injective.ne (by decide)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hi (h0.trans h1.symm)).elim
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h0,h1⟩
    · exact (hi (h0.trans h1.symm)).elim
  · have hi : π 2 ≠ π 3 := π.injective.ne (by decide)
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact (hi (h2.trans h3.symm)).elim
    · exact Or.inl ⟨h2,h3⟩
    · exact Or.inr ⟨h2,h3⟩
    · exact (hi (h2.trans h3.symm)).elim

theorem permutation_invariant (d : ℝ) (b : Fin 4 → Plane) (π : Equiv.Perm (Fin 4))
    (hπ : ∀ i, ConfigurationField.strength (π i)=ConfigurationField.strength i) :
    statistic d (fun i ↦ b (π i))=statistic d b := by
  have hs := same_sign_images π hπ
  have hpneg : (b 1-b 0)/((2*d : ℝ) : Plane)= -((b 0-b 1)/((2*d : ℝ) : Plane)) := by ring
  have hnneg : (b 3-b 2)/((2*d : ℝ) : Plane)= -((b 2-b 3)/((2*d : ℝ) : Plane)) := by ring
  rcases hs.1 with ⟨hp0,hp1⟩ | ⟨hp0,hp1⟩ <;>
    rcases hs.2 with ⟨hn2,hn3⟩ | ⟨hn2,hn3⟩ <;>
    simp only [statistic,positiveAxis,negativeAxis,hp0,hp1,hn2,hn3,hpneg,hnneg,
      pairStatistic_neg_left,pairStatistic_neg_right]

end EulerLean.Patch.ShapeStatistic
