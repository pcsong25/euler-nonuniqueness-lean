import EulerLean.Patch.WienerLogSeries

/-!
# Genuine weighted series for the reciprocal radial factor

Source: the normal factor (1+r)^(-1) in (7.13), PDF page82, and the
nonlinear estimates on page84. Every term is an actual convolution power.
On the zero-order norm ball E0<=1/2 its nonconstant geometric series is
genuinely summable in BOTH source norms, with bounds2E0 and4E1.
There is no smallness assumption on E1.

The pointwise reciprocal identity requires actual reconstruction and is
separate from this coefficient-series leaf. No contour equation or
geometric-series identity is assumed as a field of the coefficients.
-/

noncomputable section
namespace EulerLean.Patch.WienerReciprocalSeries

open WienerLogSeries

variable {G : Type*} [AddMonoid G]

def term (f : G → ℂ) (n : ℕ) (a : G) : ℂ := (-1 : ℂ) ^ (n + 1) * coefficientPower f (n + 1) a
def remainder (f : G → ℂ) (a : G) : ℂ := ∑' n, term f n a

theorem term_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hsmall : coefficientNorm w f ≤ 1 / 2) (n : ℕ) :
    Summable (fun a => w a * ‖term f n a‖) ∧
      Summable (fun a => v a * ‖term f n a‖) ∧
      coefficientNorm w (term f n) ≤ coefficientNorm w f * (1 / 2 : ℝ) ^ n ∧
      coefficientNorm v (term f n) ≤
        coefficientNorm v f * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  have hp := power_bounds w v hw hdom hwprod hvprod f hf n
  have he (a : G) : ‖term f n a‖ = ‖coefficientPower f (n + 1) a‖ := by
    simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hE0 : 0 ≤ coefficientNorm w f :=
    tsum_nonneg (fun a => mul_nonneg (zero_le_one.trans (hw a)) (norm_nonneg _))
  have hE1 : 0 ≤ coefficientNorm v f :=
    tsum_nonneg (fun a => mul_nonneg ((zero_le_one.trans (hw a)).trans (hdom a)) (norm_nonneg _))
  refine ⟨hp.1.congr (fun a => by rw [he]), hp.2.1.congr (fun a => by rw [he]), ?_, ?_⟩
  · change (∑' a, w a * ‖term f n a‖) ≤ _
    simp_rw [he]
    calc
      _ ≤ coefficientNorm w f ^ (n + 1) := hp.2.2.1
      _ = coefficientNorm w f * coefficientNorm w f ^ n := by rw [pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hsmall n) hE0
  · change (∑' a, v a * ‖term f n a‖) ≤ _
    simp_rw [he]
    calc
      _ ≤ (n + 1 : ℝ) * coefficientNorm v f * coefficientNorm w f ^ n := hp.2.2.2
      _ ≤ (n + 1 : ℝ) * coefficientNorm v f * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hsmall n) (by positivity)
      _ = _ := by ring

theorem summable_and_bounds (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hsmall : coefficientNorm w f ≤ 1 / 2) :
    Summable (fun a => w a * ‖remainder f a‖) ∧
      Summable (fun a => v a * ‖remainder f a‖) ∧
      coefficientNorm w (remainder f) ≤ 2 * coefficientNorm w f ∧
      coefficientNorm v (remainder f) ≤ 4 * coefficientNorm v f ∧
      ∀ a, Summable (fun n => term f n a) := by
  have hp := term_bounds w v hw hdom hwprod hvprod f hf hsmall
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
  obtain ⟨g0, hg0, hb0, hrows0⟩ := coefficient_series w hwpos (term f)
    (fun n => (hp n).1) (fun n => coefficientNorm w f * (1 / 2 : ℝ) ^ n)
    (hgeo.summable.mul_left _) (fun n => (hp n).2.2.1)
  obtain ⟨g1, hg1, hb1, hrows1⟩ := coefficient_series v hvpos (term f)
    (fun n => (hp n).2.1) (fun n => coefficientNorm v f * ((n + 1 : ℝ) * (1 / 2 : ℝ) ^ n))
    (hsucc.summable.mul_left _) (fun n => (hp n).2.2.2)
  have he0 : g0 = remainder f := funext fun a => (hrows0 a).2
  have he1 : g1 = remainder f := funext fun a => (hrows1 a).2
  rw [he0] at hg0 hb0
  rw [he1] at hg1 hb1
  rw [hgeo.summable.tsum_mul_left, hgeo.tsum_eq] at hb0
  rw [hsucc.summable.tsum_mul_left, hsucc.tsum_eq] at hb1
  refine ⟨hg0, hg1, ?_, ?_, fun a => (hrows0 a).1⟩ <;> nlinarith only [hb0, hb1]

end EulerLean.Patch.WienerReciprocalSeries
