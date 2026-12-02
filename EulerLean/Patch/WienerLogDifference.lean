import EulerLean.Patch.WienerLogSeries
import Mathlib.Tactic.GCongr

/-!
# Genuine weighted power and logarithmic differences

Source PDF p.84: subtraction of actual coefficient convolution powers.
Absolute weighted summability precedes every subtraction and bilinear
factorization. The first-order estimates retain separate terms for the
difference factor and for the individual background factors.

No pointwise logarithm identity or contour PDE is assumed here.
-/

noncomputable section
namespace EulerLean.Patch.WienerLogDifference
open WeightedWienerSpace WeightedWienerAlgebra WienerConvolution WienerLogSeries

variable {G : Type*}

theorem weighted_add (w : G → ℝ) (hw : ∀ a, 0 ≤ w a) (f g : G → ℂ)
    (hf : Summable (fun a => w a * ‖f a‖)) (hg : Summable (fun a => w a * ‖g a‖)) :
    Summable (fun a => w a * ‖(f + g) a‖) ∧
      coefficientNorm w (f + g) ≤ coefficientNorm w f + coefficientNorm w g := by
  have hpoint (a : G) : w a * ‖(f + g) a‖ ≤ w a * ‖f a‖ + w a * ‖g a‖ := by
    simpa only [mul_add, Pi.add_apply] using mul_le_mul_of_nonneg_left (norm_add_le (f a) (g a)) (hw a)
  have hs := (hf.add hg).of_nonneg_of_le
    (fun a => mul_nonneg (hw a) (norm_nonneg _)) hpoint
  refine ⟨hs, (Summable.tsum_le_tsum hpoint hs (hf.add hg)).trans_eq ?_⟩
  exact hf.tsum_add hg

theorem weighted_sub (w : G → ℝ) (hw : ∀ a, 0 ≤ w a) (f g : G → ℂ)
    (hf : Summable (fun a => w a * ‖f a‖)) (hg : Summable (fun a => w a * ‖g a‖)) :
    Summable (fun a => w a * ‖(f - g) a‖) := by
  apply (hf.add hg).of_nonneg_of_le (fun a => mul_nonneg (hw a) (norm_nonneg _))
  intro a
  simpa only [mul_add, Pi.sub_apply] using mul_le_mul_of_nonneg_left (norm_sub_le (f a) (g a)) (hw a)

theorem coefficients_sub (w : G → ℝ) (x y : Space G) :
    coefficients w (x - y) = coefficients w x - coefficients w y := by
  funext a
  exact (coefficientCLM w a).map_sub x y

variable [AddMonoid G]

theorem convolution_difference (w : G → ℝ) (hw : ∀ a, 1 ≤ w a)
    (hprod : ∀ a b, w (a + b) ≤ w a * w b) (f g F H : G → ℂ)
    (hf : Summable (fun a => w a * ‖f a‖)) (hg : Summable (fun a => w a * ‖g a‖))
    (hF : Summable (fun a => w a * ‖F a‖)) (hH : Summable (fun a => w a * ‖H a‖)) :
    convolution f F - convolution g H =
      convolution f (F - H) + convolution (f - g) H := by
  have hp (a : G) : 0 < w a := zero_lt_one.trans_le (hw a)
  let x := ofCoefficients hp f hf
  let y := ofCoefficients hp g hg
  let X := ofCoefficients hp F hF
  let Y := ofCoefficients hp H hH
  let B := convolutionCLM w hw hprod
  have he : B x X - B y Y = B x (X - Y) + B (x - y) Y := by
    rw [(B x).map_sub, B.map_sub]
    simp only [sub_apply]
    abel
  have hh := congrArg (coefficients w) he
  simpa only [B, coefficients_sub, coefficients_add, coefficients_convolutionCLM,
    x, y, X, Y, coefficients_ofCoefficients] using hh

theorem product_difference_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f g F H : G → ℂ)
    (hf0 : Summable (fun a => w a * ‖f a‖)) (hf1 : Summable (fun a => v a * ‖f a‖))
    (hg0 : Summable (fun a => w a * ‖g a‖)) (hg1 : Summable (fun a => v a * ‖g a‖))
    (hF0 : Summable (fun a => w a * ‖F a‖)) (hF1 : Summable (fun a => v a * ‖F a‖))
    (hH0 : Summable (fun a => w a * ‖H a‖)) (hH1 : Summable (fun a => v a * ‖H a‖)) :
    Summable (fun a => w a * ‖(convolution f F - convolution g H) a‖) ∧
      Summable (fun a => v a * ‖(convolution f F - convolution g H) a‖) ∧
      coefficientNorm w (convolution f F - convolution g H) ≤
        coefficientNorm w f * coefficientNorm w (F - H) +
          coefficientNorm w (f - g) * coefficientNorm w H ∧
      coefficientNorm v (convolution f F - convolution g H) ≤
        (coefficientNorm v f * coefficientNorm w (F - H) +
          coefficientNorm w f * coefficientNorm v (F - H)) +
        (coefficientNorm v (f - g) * coefficientNorm w H +
          coefficientNorm w (f - g) * coefficientNorm v H) := by
  have hw0 (a : G) : 0 ≤ w a := zero_le_one.trans (hw a)
  have hv0 (a : G) : 0 ≤ v a := (hw0 a).trans (hdom a)
  have hd0 := weighted_sub w hw0 f g hf0 hg0
  have hd1 := weighted_sub v hv0 f g hf1 hg1
  have hD0 := weighted_sub w hw0 F H hF0 hH0
  have hD1 := weighted_sub v hv0 F H hF1 hH1
  have hL0 := (weighted_algebra_bound w hw hwprod f (F - H) hf0 hD0).2
  have hR0 := (weighted_algebra_bound w hw hwprod (f - g) H hd0 hH0).2
  have hL1 := (weighted_product_rule w v hw hv0 hvprod f (F - H) hf0 hf1 hD0 hD1).2
  have hR1 := (weighted_product_rule w v hw hv0 hvprod (f - g) H hd0 hd1 hH0 hH1).2
  have ha0 := weighted_add w hw0 _ _ hL0.1 hR0.1
  have ha1 := weighted_add v hv0 _ _ hL1.1 hR1.1
  rw [convolution_difference w hw hwprod f g F H hf0 hg0 hF0 hH0]
  exact ⟨ha0.1, ha1.1, ha0.2.trans (add_le_add hL0.2 hR0.2),
    ha1.2.trans (add_le_add hL1.2 hR1.2)⟩

theorem power_difference_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f g : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hg : Summable (fun a => v a * ‖g a‖))
    {A B : ℝ} (hfA : coefficientNorm w f ≤ A) (hgA : coefficientNorm w g ≤ A)
    (hfB : coefficientNorm v f ≤ B) (hgB : coefficientNorm v g ≤ B) (n : ℕ) :
    Summable (fun a => w a * ‖(coefficientPower f (n + 2) - coefficientPower g (n + 2)) a‖) ∧
      Summable (fun a => v a * ‖(coefficientPower f (n + 2) - coefficientPower g (n + 2)) a‖) ∧
      coefficientNorm w (coefficientPower f (n + 2) - coefficientPower g (n + 2)) ≤
        (n + 2 : ℝ) * A ^ (n + 1) * coefficientNorm w (f - g) ∧
      coefficientNorm v (coefficientPower f (n + 2) - coefficientPower g (n + 2)) ≤
        (n + 2 : ℝ) * A ^ (n + 1) * coefficientNorm v (f - g) +
        (n + 2 : ℝ) * (n + 1 : ℝ) * A ^ n * B * coefficientNorm w (f - g) := by
  have hw0 (a : G) : 0 ≤ w a := zero_le_one.trans (hw a)
  have hv0 (a : G) : 0 ≤ v a := (hw0 a).trans (hdom a)
  have hpos0 (F : G → ℂ) : 0 ≤ coefficientNorm w F :=
    tsum_nonneg (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
  have hpos1 (F : G → ℂ) : 0 ≤ coefficientNorm v F :=
    tsum_nonneg (fun a => mul_nonneg (hv0 a) (norm_nonneg _))
  have hA : 0 ≤ A := (hpos0 f).trans hfA
  have hB : 0 ≤ B := (hpos1 f).trans hfB
  have hgpos0 := hpos0 g
  have hgpos1 := hpos1 g
  have hd0 := hpos0 (f - g)
  have hd1 := hpos1 (f - g)
  have hf0 := hf.of_nonneg_of_le (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
    (fun a => mul_le_mul_of_nonneg_right (hdom a) (norm_nonneg _))
  have hg0 := hg.of_nonneg_of_le (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
    (fun a => mul_le_mul_of_nonneg_right (hdom a) (norm_nonneg _))
  have hpF := power_bounds w v hw hdom hwprod hvprod f hf
  have hpG := power_bounds w v hw hdom hwprod hvprod g hg
  have hstep (k : ℕ) := product_difference_bounds w v hw hdom hwprod hvprod
    f g (coefficientPower f (k + 1)) (coefficientPower g (k + 1))
    hf0 hf hg0 hg (hpF k).1 (hpF k).2.1 (hpG k).1 (hpG k).2.1
  induction n with
  | zero =>
      have htwo (F : G → ℂ) : coefficientPower F 2 = convolution F F := by
        change convolution F (coefficientPower F 1) = _
        rw [coefficientPower_one]
      rw [htwo f, htwo g]
      have hp := hstep 0
      simp only [Nat.zero_add, coefficientPower_one] at hp
      refine ⟨hp.1, hp.2.1, ?_, ?_⟩
      · calc
          _ ≤ coefficientNorm w f * coefficientNorm w (f - g) +
              coefficientNorm w (f - g) * coefficientNorm w g := hp.2.2.1
          _ ≤ A * coefficientNorm w (f - g) + coefficientNorm w (f - g) * A := by gcongr
          _ = _ := by norm_num; ring
      · calc
          _ ≤ (coefficientNorm v f * coefficientNorm w (f - g) +
              coefficientNorm w f * coefficientNorm v (f - g)) +
              (coefficientNorm v (f - g) * coefficientNorm w g +
              coefficientNorm w (f - g) * coefficientNorm v g) := hp.2.2.2
          _ ≤ (B * coefficientNorm w (f - g) + A * coefficientNorm v (f - g)) +
              (coefficientNorm v (f - g) * A + coefficientNorm w (f - g) * B) := by gcongr
          _ = _ := by norm_num; ring
  | succ n ih =>
      have hp := hstep (n + 1)
      have hdP0 := hpos0 (coefficientPower f (n + 2) - coefficientPower g (n + 2))
      have hdP1 := hpos1 (coefficientPower f (n + 2) - coefficientPower g (n + 2))
      have hG0 : coefficientNorm w (coefficientPower g (n + 2)) ≤ A ^ (n + 2) :=
        (hpG (n + 1)).2.2.1.trans (pow_le_pow_left₀ (hpos0 g) hgA _)
      have hG1 : coefficientNorm v (coefficientPower g (n + 2)) ≤
          (n + 2 : ℝ) * B * A ^ (n + 1) := by
        calc
          _ ≤ ((n + 1 : ℕ) + 1 : ℝ) * coefficientNorm v g * coefficientNorm w g ^ (n + 1) :=
            (hpG (n + 1)).2.2.2
          _ ≤ ((n + 1 : ℕ) + 1 : ℝ) * B * A ^ (n + 1) := by gcongr
          _ = _ := by push_cast; ring
      refine ⟨hp.1, hp.2.1, ?_, ?_⟩
      · calc
          _ ≤ coefficientNorm w f * coefficientNorm w
                (coefficientPower f (n + 2) - coefficientPower g (n + 2)) +
              coefficientNorm w (f - g) * coefficientNorm w (coefficientPower g (n + 2)) := hp.2.2.1
          _ ≤ A * ((n + 2 : ℝ) * A ^ (n + 1) * coefficientNorm w (f - g)) +
              coefficientNorm w (f - g) * A ^ (n + 2) := by gcongr; exact ih.2.2.1
          _ = _ := by simp only [Nat.cast_succ, pow_succ]; ring

      · calc
          _ ≤ (coefficientNorm v f * coefficientNorm w
                  (coefficientPower f (n + 2) - coefficientPower g (n + 2)) +
                coefficientNorm w f * coefficientNorm v
                  (coefficientPower f (n + 2) - coefficientPower g (n + 2))) +
              (coefficientNorm v (f - g) * coefficientNorm w (coefficientPower g (n + 2)) +
                coefficientNorm w (f - g) * coefficientNorm v (coefficientPower g (n + 2))) := hp.2.2.2
          _ ≤ (B * ((n + 2 : ℝ) * A ^ (n + 1) * coefficientNorm w (f - g)) +
                A * ((n + 2 : ℝ) * A ^ (n + 1) * coefficientNorm v (f - g) +
                  (n + 2 : ℝ) * (n + 1 : ℝ) * A ^ n * B * coefficientNorm w (f - g))) +
              (coefficientNorm v (f - g) * A ^ (n + 2) +
                coefficientNorm w (f - g) * ((n + 2 : ℝ) * B * A ^ (n + 1))) := by
            gcongr
            · exact ih.2.2.1
            · exact ih.2.2.2
          _ = _ := by simp only [Nat.cast_succ, pow_succ]; ring

theorem log_term_difference_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f g : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hg : Summable (fun a => v a * ‖g a‖))
    {A B : ℝ} (hfA : coefficientNorm w f ≤ A) (hgA : coefficientNorm w g ≤ A)
    (hfB : coefficientNorm v f ≤ B) (hgB : coefficientNorm v g ≤ B)
    (hsmall : A ≤ 1 / 2) (n : ℕ) :
    Summable (fun a => w a * ‖(logTerm f n - logTerm g n) a‖) ∧
      Summable (fun a => v a * ‖(logTerm f n - logTerm g n) a‖) ∧
      coefficientNorm w (logTerm f n - logTerm g n) ≤
        (A * coefficientNorm w (f - g)) * (1 / 2 : ℝ) ^ n ∧
      coefficientNorm v (logTerm f n - logTerm g n) ≤
        (A * coefficientNorm v (f - g)) * (1 / 2 : ℝ) ^ n +
        (B * coefficientNorm w (f - g)) * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  have hw0 (a : G) : 0 ≤ w a := zero_le_one.trans (hw a)
  have hv0 (a : G) : 0 ≤ v a := (hw0 a).trans (hdom a)
  have hN0 (F : G → ℂ) : 0 ≤ coefficientNorm w F :=
    tsum_nonneg (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
  have hN1 (F : G → ℂ) : 0 ≤ coefficientNorm v F :=
    tsum_nonneg (fun a => mul_nonneg (hv0 a) (norm_nonneg _))
  have hA : 0 ≤ A := (hN0 f).trans hfA
  have hB : 0 ≤ B := (hN1 f).trans hfB
  have hd0 := hN0 (f - g)
  have hd1 := hN1 (f - g)
  have hp := power_difference_bounds w v hw hdom hwprod hvprod f g hf hg hfA hgA hfB hgB n
  have he : logTerm f n - logTerm g n = fun a => logScalar n *
      (coefficientPower f (n + 2) - coefficientPower g (n + 2)) a := by
    funext a
    simp only [logTerm, Pi.sub_apply]
    ring
  have hi : 0 ≤ (n + 2 : ℝ)⁻¹ := by positivity
  have hn : (n + 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (hp.1.mul_left ‖logScalar n‖).congr
    intro a
    simp only [norm_mul]
    ring
  · apply (hp.2.1.mul_left ‖logScalar n‖).congr
    intro a
    simp only [norm_mul]
    ring
  · rw [coefficientNorm_const_mul, norm_logScalar]
    calc
      _ ≤ (n + 2 : ℝ)⁻¹ * ((n + 2 : ℝ) * A ^ (n + 1) * coefficientNorm w (f - g)) :=
        mul_le_mul_of_nonneg_left hp.2.2.1 hi
      _ = (A * coefficientNorm w (f - g)) * A ^ n := by rw [pow_succ]; field_simp [hn]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hsmall n) (mul_nonneg hA hd0)
  · rw [coefficientNorm_const_mul, norm_logScalar]
    calc
      _ ≤ (n + 2 : ℝ)⁻¹ * ((n + 2 : ℝ) * A ^ (n + 1) * coefficientNorm v (f - g) +
          (n + 2 : ℝ) * (n + 1 : ℝ) * A ^ n * B * coefficientNorm w (f - g)) :=
        mul_le_mul_of_nonneg_left hp.2.2.2 hi
      _ = (A * coefficientNorm v (f - g)) * A ^ n +
          (B * coefficientNorm w (f - g)) * ((n + 1 : ℝ) * A ^ n) := by
        rw [pow_succ]
        field_simp [hn]
      _ ≤ _ := by gcongr

def logRemainder (f : G → ℂ) (a : G) : ℂ := ∑' n, logTerm f n a

theorem log_remainder_difference_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f g : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hg : Summable (fun a => v a * ‖g a‖))
    {A B : ℝ} (hfA : coefficientNorm w f ≤ A) (hgA : coefficientNorm w g ≤ A)
    (hfB : coefficientNorm v f ≤ B) (hgB : coefficientNorm v g ≤ B)
    (hsmall : A ≤ 1 / 2) :
    Summable (fun a => w a * ‖(logRemainder f - logRemainder g) a‖) ∧
      Summable (fun a => v a * ‖(logRemainder f - logRemainder g) a‖) ∧
      coefficientNorm w (logRemainder f - logRemainder g) ≤ 2 * A * coefficientNorm w (f - g) ∧
      coefficientNorm v (logRemainder f - logRemainder g) ≤
        2 * A * coefficientNorm v (f - g) + 4 * B * coefficientNorm w (f - g) := by
  have hp := log_term_difference_bounds w v hw hdom hwprod hvprod f g hf hg hfA hgA hfB hgB hsmall
  have hwpos (a : G) : 0 < w a := zero_lt_one.trans_le (hw a)
  have hvpos (a : G) : 0 < v a := (hwpos a).trans_le (hdom a)
  have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
    norm_num
  have hnat : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    have hh := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    norm_num at hh
    exact hh
  have hsucc : HasSum (fun n : ℕ => (n + 1 : ℝ) * (1 / 2 : ℝ) ^ n) 4 := by
    convert hnat.add hgeo using 1
    · funext n; ring
    · norm_num
  let b0 : ℕ → ℝ := fun n => (A * coefficientNorm w (f - g)) * (1 / 2 : ℝ) ^ n
  let b1 : ℕ → ℝ := fun n => (A * coefficientNorm v (f - g)) * (1 / 2 : ℝ) ^ n +
    (B * coefficientNorm w (f - g)) * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ n)
  have hb0 : Summable b0 := hgeo.summable.mul_left _
  have hb1 : Summable b1 := (hgeo.summable.mul_left _).add (hsucc.summable.mul_left _)
  obtain ⟨r0, hr0, hbound0, hrows0⟩ := coefficient_series w hwpos
    (fun n => logTerm f n - logTerm g n) (fun n => (hp n).1) b0 hb0 (fun n => (hp n).2.2.1)
  obtain ⟨r1, hr1, hbound1, hrows1⟩ := coefficient_series v hvpos
    (fun n => logTerm f n - logTerm g n) (fun n => (hp n).2.1) b1 hb1 (fun n => (hp n).2.2.2)
  obtain ⟨F, _, _, _, _, hF⟩ := exists_log_remainder w v hw hdom hwprod hvprod f hf (hfA.trans hsmall)
  obtain ⟨H, _, _, _, _, hH⟩ := exists_log_remainder w v hw hdom hwprod hvprod g hg (hgA.trans hsmall)
  have he0 : r0 = logRemainder f - logRemainder g := by
    funext a
    exact (hrows0 a).2.trans ((hF a).1.tsum_sub (hH a).1)
  have he1 : r1 = logRemainder f - logRemainder g := by
    funext a
    exact (hrows1 a).2.trans ((hF a).1.tsum_sub (hH a).1)
  rw [he0] at hr0 hbound0
  rw [he1] at hr1 hbound1
  refine ⟨hr0, hr1, ?_, ?_⟩
  · rw [show (∑' n, b0 n) = (A * coefficientNorm w (f - g)) * 2 by
      exact (hgeo.summable.tsum_mul_left _).trans
        (congrArg (fun z => (A * coefficientNorm w (f - g)) * z) hgeo.tsum_eq)] at hbound0
    nlinarith only [hbound0]
  · have he : (∑' n, b1 n) = (A * coefficientNorm v (f - g)) * 2 +
        (B * coefficientNorm w (f - g)) * 4 := by
      change (∑' n : ℕ, ((A * coefficientNorm v (f - g)) * (1 / 2 : ℝ) ^ n +
        (B * coefficientNorm w (f - g)) * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ n))) = _
      rw [(hgeo.summable.mul_left _).tsum_add (hsucc.summable.mul_left _),
        hgeo.summable.tsum_mul_left, hsucc.summable.tsum_mul_left, hgeo.tsum_eq, hsucc.tsum_eq]
    rw [he] at hbound1
    nlinarith only [hbound1]

theorem tame_log_remainder_difference (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f g : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hg : Summable (fun a => v a * ‖g a‖))
    (hfsmall : coefficientNorm w f ≤ 1 / 2) (hgsmall : coefficientNorm w g ≤ 1 / 2) :
    Summable (fun a => w a * ‖(logRemainder f - logRemainder g) a‖) ∧
      Summable (fun a => v a * ‖(logRemainder f - logRemainder g) a‖) ∧
      coefficientNorm w (logRemainder f - logRemainder g) ≤
        2 * (coefficientNorm w f + coefficientNorm w g) * coefficientNorm w (f - g) ∧
      coefficientNorm v (logRemainder f - logRemainder g) ≤
        2 * (coefficientNorm w f + coefficientNorm w g) * coefficientNorm v (f - g) +
        4 * (coefficientNorm v f + coefficientNorm v g) * coefficientNorm w (f - g) := by
  have hN0 (F : G → ℂ) : 0 ≤ coefficientNorm w F :=
    tsum_nonneg (fun a => mul_nonneg (zero_le_one.trans (hw a)) (norm_nonneg _))
  have hN1 (F : G → ℂ) : 0 ≤ coefficientNorm v F :=
    tsum_nonneg (fun a => mul_nonneg ((zero_le_one.trans (hw a)).trans (hdom a)) (norm_nonneg _))
  have hm0 : max (coefficientNorm w f) (coefficientNorm w g) ≤ coefficientNorm w f + coefficientNorm w g :=
    max_le (le_add_of_nonneg_right (hN0 g)) (le_add_of_nonneg_left (hN0 f))
  have hm1 : max (coefficientNorm v f) (coefficientNorm v g) ≤ coefficientNorm v f + coefficientNorm v g :=
    max_le (le_add_of_nonneg_right (hN1 g)) (le_add_of_nonneg_left (hN1 f))
  obtain ⟨hs0, hs1, hb0, hb1⟩ := log_remainder_difference_bounds w v hw hdom hwprod hvprod f g hf hg
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) (max_le hfsmall hgsmall)
  have hd0 := hN0 (f - g)
  have hd1 := hN1 (f - g)
  refine ⟨hs0, hs1, hb0.trans ?_, hb1.trans ?_⟩ <;> gcongr

theorem pair_log_remainder_difference {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : ℤ × ℤ → ℂ)
    (hf : Summable (fun p => pairWeight ρ 1 p * ‖f p‖))
    (hg : Summable (fun p => pairWeight ρ 1 p * ‖g p‖))
    (hfsmall : pairWienerNorm ρ 0 f ≤ 1 / 2) (hgsmall : pairWienerNorm ρ 0 g ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖(logRemainder f - logRemainder g) p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖(logRemainder f - logRemainder g) p‖) ∧
      pairWienerNorm ρ 0 (logRemainder f - logRemainder g) ≤
        2 * (pairWienerNorm ρ 0 f + pairWienerNorm ρ 0 g) * pairWienerNorm ρ 0 (f - g) ∧
      pairWienerNorm ρ 1 (logRemainder f - logRemainder g) ≤
        2 * (pairWienerNorm ρ 0 f + pairWienerNorm ρ 0 g) * pairWienerNorm ρ 1 (f - g) +
        4 * (pairWienerNorm ρ 1 f + pairWienerNorm ρ 1 g) * pairWienerNorm ρ 0 (f - g) := by
  have h := pair_weight_laws hρ
  have hdom (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    simp only [pairWeight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  exact tame_log_remainder_difference _ _ h.1 hdom h.2.2.1 h.2.2.2 f g hf hg hfsmall hgsmall

end EulerLean.Patch.WienerLogDifference
