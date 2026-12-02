import EulerLean.Patch.WeightedWienerLaws
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Actual convolution powers and logarithmic remainder series

Source PDF pages83--84: all powers are actual infinite coefficient
convolutions starting at the delta sequence. Every weighted infinite sum
used below has a proved summability certificate. The first-order product
rule gives the factor j in the jth power estimate; this is essential for
the logarithmic first-derivative estimate. On a zero-order norm ball of
radius one half, the actual complete-space logarithmic remainder series
is summable, with bounds 2 E0^2 and 2 E0 E1 in the two respective norms.

No pointwise logarithm identity, analytic contour equation or PDE
existence claim is assigned to these coefficient series.
-/

noncomputable section
namespace EulerLean.Patch.WienerLogSeries

open WeightedWienerSpace WienerConvolution WeightedWienerLaws

variable {G : Type*} [AddMonoid G]

def coefficientPower (f : G → ℂ) : ℕ → G → ℂ
  | 0 => Set.indicator {0} (fun _ => 1)
  | n + 1 => convolution f (coefficientPower f n)

theorem coefficientPower_one (f : G → ℂ) : coefficientPower f 1 = f :=
  DiscreteConvolution.addConvolution_indicator_zero_right
    (LinearMap.mul ℂ ℂ) f 1 (fun z => mul_one z)

def coefficientNorm (w : G → ℝ) (f : G → ℂ) : ℝ := ∑' a, w a * ‖f a‖

theorem power_zero (w : G → ℝ) (hw : ∀ a, 0 < w a) (f : G → ℂ) :
    Summable (fun a => w a * ‖coefficientPower f 0 a‖) ∧
      coefficientNorm w (coefficientPower f 0) = w 0 := by
  have hs := summable_coefficients hw (unit w)
  rw [coefficients_unit w hw] at hs
  have hn := norm_eq_weighted_sum hw (unit w)
  rw [coefficients_unit w hw] at hn
  exact ⟨hs, hn.symm.trans (norm_unit w hw)⟩

theorem power_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖)) (n : ℕ) :
    Summable (fun a => w a * ‖coefficientPower f (n + 1) a‖) ∧
      Summable (fun a => v a * ‖coefficientPower f (n + 1) a‖) ∧
      coefficientNorm w (coefficientPower f (n + 1)) ≤ coefficientNorm w f ^ (n + 1) ∧
      coefficientNorm v (coefficientPower f (n + 1)) ≤
        (n + 1 : ℝ) * coefficientNorm v f * coefficientNorm w f ^ n := by
  have hw0 (a : G) : 0 ≤ w a := zero_le_one.trans (hw a)
  have hv0 (a : G) : 0 ≤ v a := (hw0 a).trans (hdom a)
  have hf0 : Summable (fun a => w a * ‖f a‖) :=
    hf.of_nonneg_of_le (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
      (fun a => mul_le_mul_of_nonneg_right (hdom a) (norm_nonneg _))
  have hE0 : 0 ≤ coefficientNorm w f := tsum_nonneg (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
  have hE1 : 0 ≤ coefficientNorm v f := tsum_nonneg (fun a => mul_nonneg (hv0 a) (norm_nonneg _))
  induction n with
  | zero =>
      simpa only [Nat.zero_add, coefficientPower_one, pow_one, Nat.cast_zero,
        zero_add, one_mul, pow_zero, mul_one] using
        (show Summable (fun a => w a * ‖f a‖) ∧ Summable (fun a => v a * ‖f a‖) ∧
          coefficientNorm w f ≤ coefficientNorm w f ∧ coefficientNorm v f ≤ coefficientNorm v f from
          ⟨hf0, hf, le_rfl, le_rfl⟩)
  | succ n ih =>
      obtain ⟨hp0, hp1, hb0, hb1⟩ := ih
      have h0 := (weighted_algebra_bound w hw hwprod f (coefficientPower f (n + 1)) hf0 hp0).2
      have h1 := (weighted_product_rule w v hw hv0 hvprod f (coefficientPower f (n + 1))
        hf0 hf hp0 hp1).2
      refine ⟨h0.1, h1.1, ?_, ?_⟩
      · calc
          _ ≤ coefficientNorm w f * coefficientNorm w (coefficientPower f (n + 1)) := h0.2
          _ ≤ coefficientNorm w f * coefficientNorm w f ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hb0 hE0
          _ = coefficientNorm w f ^ (n.succ + 1) := by simp only [pow_succ]; ring
      · calc
          _ ≤ coefficientNorm v f * coefficientNorm w (coefficientPower f (n + 1)) +
              coefficientNorm w f * coefficientNorm v (coefficientPower f (n + 1)) := h1.2
          _ ≤ coefficientNorm v f * coefficientNorm w f ^ (n + 1) +
              coefficientNorm w f * ((n + 1 : ℝ) * coefficientNorm v f * coefficientNorm w f ^ n) :=
            add_le_add (mul_le_mul_of_nonneg_left hb0 hE1) (mul_le_mul_of_nonneg_left hb1 hE0)
          _ = (n.succ + 1 : ℝ) * coefficientNorm v f * coefficientNorm w f ^ n.succ := by
            simp only [Nat.cast_succ, pow_succ]
            ring

theorem zero_order_power_bound (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a) (hwzero : w 0 = 1)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖)) (n : ℕ) :
    Summable (fun a => w a * ‖coefficientPower f n a‖) ∧
      coefficientNorm w (coefficientPower f n) ≤ coefficientNorm w f ^ n := by
  cases n with
  | zero =>
      obtain ⟨hs, he⟩ := power_zero w (fun a => zero_lt_one.trans_le (hw a)) f
      exact ⟨hs, by rw [he, hwzero, pow_zero]⟩
  | succ n =>
      have hp := power_bounds w v hw hdom hwprod hvprod f hf n
      exact ⟨hp.1, hp.2.2.1⟩

omit [AddMonoid G] in
theorem coefficient_series (w : G → ℝ) (hw : ∀ a, 0 < w a)
    (F : ℕ → G → ℂ) (hF : ∀ n, Summable (fun a => w a * ‖F n a‖))
    (b : ℕ → ℝ) (hb : Summable b) (hbound : ∀ n, coefficientNorm w (F n) ≤ b n) :
    ∃ g : G → ℂ, Summable (fun a => w a * ‖g a‖) ∧
      coefficientNorm w g ≤ ∑' n, b n ∧
      ∀ a, Summable (fun n => F n a) ∧ g a = ∑' n, F n a := by
  let A : ℕ → Space G := fun n => ofCoefficients hw (F n) (hF n)
  have hn (n : ℕ) : ‖A n‖ = coefficientNorm w (F n) := by
    rw [norm_eq_weighted_sum hw]
    simp only [A, coefficients_ofCoefficients]
    rfl
  have hnorm : Summable (fun n => ‖A n‖) :=
    hb.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hn n).le.trans (hbound n))
  have hs : Summable A := hnorm.of_norm
  refine ⟨coefficients w (∑' n, A n), summable_coefficients hw _, ?_, ?_⟩
  · rw [coefficientNorm, ← norm_eq_weighted_sum hw]
    exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum
      (fun n => (hn n).le.trans (hbound n)) hnorm hb)
  · intro a
    have he (n : ℕ) : coefficientCLM w a (A n) = F n a :=
      congrFun (coefficients_ofCoefficients hw (F n) (hF n)) a
    refine ⟨((coefficientCLM w a).summable hs).congr he, ?_⟩
    change coefficientCLM w a (∑' n, A n) = _
    rw [(coefficientCLM w a).map_tsum hs]
    exact tsum_congr he

def logScalar (n : ℕ) : ℂ := (-1 : ℂ) ^ (n + 3) / (n + 2 : ℂ)

theorem norm_logScalar (n : ℕ) : ‖logScalar n‖ = (n + 2 : ℝ)⁻¹ := by
  simp only [logScalar, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
  congr 1
  simpa only [Nat.cast_add, Nat.cast_ofNat] using Complex.norm_natCast (n + 2)

def logTerm (f : G → ℂ) (n : ℕ) (a : G) : ℂ :=
  logScalar n * coefficientPower f (n + 2) a

omit [AddMonoid G] in
theorem coefficientNorm_const_mul (w : G → ℝ) (c : ℂ) (f : G → ℂ) :
    coefficientNorm w (fun a => c * f a) = ‖c‖ * coefficientNorm w f := by
  simp only [coefficientNorm, norm_mul]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  ring

theorem log_term_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hsmall : coefficientNorm w f ≤ 1 / 2) (n : ℕ) :
    Summable (fun a => w a * ‖logTerm f n a‖) ∧
      Summable (fun a => v a * ‖logTerm f n a‖) ∧
      coefficientNorm w (logTerm f n) ≤ coefficientNorm w f ^ 2 * (1 / 2 : ℝ) ^ n ∧
      coefficientNorm v (logTerm f n) ≤
        (coefficientNorm w f * coefficientNorm v f) * (1 / 2 : ℝ) ^ n := by
  have hw0 (a : G) : 0 ≤ w a := zero_le_one.trans (hw a)
  have hv0 (a : G) : 0 ≤ v a := (hw0 a).trans (hdom a)
  have hE0 : 0 ≤ coefficientNorm w f := tsum_nonneg (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
  have hE1 : 0 ≤ coefficientNorm v f := tsum_nonneg (fun a => mul_nonneg (hv0 a) (norm_nonneg _))
  have hp := power_bounds w v hw hdom hwprod hvprod f hf (n + 1)
  have hi : 0 ≤ (n + 2 : ℝ)⁻¹ := by positivity
  have hi1 : (n + 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hn : (n + 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hb1 : coefficientNorm v (coefficientPower f (n + 2)) ≤
      (n + 2 : ℝ) * coefficientNorm v f * coefficientNorm w f ^ (n + 1) := by
    convert hp.2.2.2 using 1
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (hp.1.mul_left ‖logScalar n‖).congr
    intro a
    simp only [logTerm, norm_mul]
    ring
  · apply (hp.2.1.mul_left ‖logScalar n‖).congr
    intro a
    simp only [logTerm, norm_mul]
    ring
  · change coefficientNorm w (fun a => logScalar n * coefficientPower f (n + 2) a) ≤ _
    rw [coefficientNorm_const_mul, norm_logScalar]
    calc
      _ ≤ (n + 2 : ℝ)⁻¹ * coefficientNorm w f ^ (n + 2) :=
        mul_le_mul_of_nonneg_left hp.2.2.1 hi
      _ ≤ coefficientNorm w f ^ (n + 2) :=
        mul_le_of_le_one_left (pow_nonneg hE0 _) hi1
      _ = coefficientNorm w f ^ 2 * coefficientNorm w f ^ n := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hsmall n) (sq_nonneg _)
  · change coefficientNorm v (fun a => logScalar n * coefficientPower f (n + 2) a) ≤ _
    rw [coefficientNorm_const_mul, norm_logScalar]
    calc
      _ ≤ (n + 2 : ℝ)⁻¹ * ((n + 2 : ℝ) * coefficientNorm v f * coefficientNorm w f ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hb1 hi
      _ = (coefficientNorm w f * coefficientNorm v f) * coefficientNorm w f ^ n := by
        rw [pow_succ]
        field_simp [hn]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hsmall n) (mul_nonneg hE0 hE1)

theorem exists_log_remainder (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hsmall : coefficientNorm w f ≤ 1 / 2) :
    ∃ g : G → ℂ, Summable (fun a => w a * ‖g a‖) ∧
      Summable (fun a => v a * ‖g a‖) ∧
      coefficientNorm w g ≤ 2 * coefficientNorm w f ^ 2 ∧
      coefficientNorm v g ≤ 2 * coefficientNorm w f * coefficientNorm v f ∧
      ∀ a, Summable (fun n => logTerm f n a) ∧ g a = ∑' n, logTerm f n a := by
  have hwpos (a : G) : 0 < w a := zero_lt_one.trans_le (hw a)
  have hvpos (a : G) : 0 < v a := (hwpos a).trans_le (hdom a)
  have hp := log_term_bounds w v hw hdom hwprod hvprod f hf hsmall
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨g0, hg0, hb0, hc0⟩ := coefficient_series w hwpos (logTerm f)
    (fun n => (hp n).1) (fun n => coefficientNorm w f ^ 2 * (1 / 2 : ℝ) ^ n)
    (hgeo.mul_left _) (fun n => (hp n).2.2.1)
  obtain ⟨g1, hg1, hb1, hc1⟩ := coefficient_series v hvpos (logTerm f)
    (fun n => (hp n).2.1) (fun n => (coefficientNorm w f * coefficientNorm v f) * (1 / 2 : ℝ) ^ n)
    (hgeo.mul_left _) (fun n => (hp n).2.2.2)
  have heq : g0 = g1 := funext (fun a => (hc0 a).2.trans (hc1 a).2.symm)
  rw [heq] at hg0 hb0
  refine ⟨g1, hg0, hg1, ?_, ?_, hc1⟩
  · rw [hgeo.tsum_mul_left, hsum] at hb0
    nlinarith only [hb0]
  · rw [hgeo.tsum_mul_left, hsum] at hb1
    nlinarith only [hb1]

theorem summable_log_series (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hsmall : coefficientNorm w f ≤ 1 / 2) :
    Summable (fun n => ofCoefficients
      (fun a => (zero_lt_one.trans_le (hw a)).trans_le (hdom a)) (logTerm f n)
      (log_term_bounds w v hw hdom hwprod hvprod f hf hsmall n).2.1) := by
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_norm
  apply (hgeo.mul_left (coefficientNorm w f * coefficientNorm v f)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  rw [norm_eq_weighted_sum
    (fun a => (zero_lt_one.trans_le (hw a)).trans_le (hdom a)), coefficients_ofCoefficients]
  exact (log_term_bounds w v hw hdom hwprod hvprod f hf hsmall n).2.2.2

theorem one_angle_log_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℤ → ℂ)
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖))
    (hsmall : CircularMultiplier.wienerNorm ρ 0 f ≤ 1 / 2) :
    ∃ g : ℤ → ℂ, Summable (fun m => CircularMultiplier.weight ρ 0 m * ‖g m‖) ∧
      Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖g m‖) ∧
      CircularMultiplier.wienerNorm ρ 0 g ≤ 2 * CircularMultiplier.wienerNorm ρ 0 f ^ 2 ∧
      CircularMultiplier.wienerNorm ρ 1 g ≤
        2 * CircularMultiplier.wienerNorm ρ 0 f * CircularMultiplier.wienerNorm ρ 1 f ∧
      ∀ m, Summable (fun n => logTerm f n m) ∧ g m = ∑' n, logTerm f n m := by
  have h := one_angle_weight_laws hρ
  have hdom (m : ℤ) : CircularMultiplier.weight ρ 0 m ≤ CircularMultiplier.weight ρ 1 m := by
    simp only [CircularMultiplier.weight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [abs_nonneg (m : ℝ)])
  exact exists_log_remainder _ _ h.1 hdom h.2.2.1 h.2.2.2 f hf hsmall

theorem pair_log_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℤ × ℤ → ℂ)
    (hf : Summable (fun p => pairWeight ρ 1 p * ‖f p‖))
    (hsmall : pairWienerNorm ρ 0 f ≤ 1 / 2) :
    ∃ g : ℤ × ℤ → ℂ, Summable (fun p => pairWeight ρ 0 p * ‖g p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖g p‖) ∧
      pairWienerNorm ρ 0 g ≤ 2 * pairWienerNorm ρ 0 f ^ 2 ∧
      pairWienerNorm ρ 1 g ≤ 2 * pairWienerNorm ρ 0 f * pairWienerNorm ρ 1 f ∧
      ∀ p, Summable (fun n => logTerm f n p) ∧ g p = ∑' n, logTerm f n p := by
  have h := pair_weight_laws hρ
  have hdom (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    simp only [pairWeight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  exact exists_log_remainder _ _ h.1 hdom h.2.2.1 h.2.2.2 f hf hsmall

end EulerLean.Patch.WienerLogSeries
