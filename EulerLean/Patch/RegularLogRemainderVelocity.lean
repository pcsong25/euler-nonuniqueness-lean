import EulerLean.Patch.WienerNormalRemainder
import EulerLean.Patch.WienerLogDifference
import EulerLean.Patch.TwoAngleVelocityRow
import Mathlib.Tactic

/-!
# Actual regular-log nonlinear velocity arrays and their source bounds

Source PDF p.84, the THREE terms after subtracting the regular-log linear
contribution. The literal coefficient arrays are
`L = (Tplus + Tminus)/2`, `R = (logRemainder Tplus + logRemainder Tminus)/2`,
and `B = secondAxis (I*f + derivativeCoefficients f)`. Their actual nonlinear
array is `I*R + L*B + R*B`, using genuine infinite coefficient convolution.
The remaining beta phase exp(I*beta) is handled by the actual row operator.

For genuine W(rho,2) input and only E1<=1/2, all component and output weighted
sums are proved summable BEFORE bounds: L0,B0<=E1, L1,B1<=E2,
R0<=2E1^2 and R1<=2E1*E2. The tangent bound uses the actual |m+1| frequency;
its zero at m=-1 is retained. Genuine convolution algebra/product estimates
give the three-term pair bounds 4E1^2 and 6E1*E2.

The actual unnormalized row contributes 2*pi; the physical factor -epsilon/pi
therefore gives velocity coefficients with bounds 8*|epsilon|*E1^2 and
12*|epsilon|*E1*E2. No smallness of E2 or graph reality is used.
The actual reconstruction/three-term angular integral is proved separately
in `RegularLogRemainderIntegral`. This module assumes no chord-log identity,
full contour Frechet derivative, nonlinear radial equation or evolution.
-/

noncomputable section
namespace EulerLean.Patch.RegularLogRemainderVelocity
open Set Filter MeasureTheory Complex CircularMultiplier WienerConvolution WienerDividedDifference
open WienerDividedDifferenceFunctions WienerLogSeries WienerLogDifference FourierAngularDerivative
open scoped Topology Interval
local notation "P" => ℤ × ℤ

def linear (f : ℤ → ℂ) : P → ℂ := (1 / 2 : ℂ) • (plusCoefficients f + minusCoefficients f)
def remainder (f : ℤ → ℂ) : P → ℂ :=
  (1 / 2 : ℂ) • (logRemainder (plusCoefficients f) + logRemainder (minusCoefficients f))
def tangentCoefficients (f : ℤ → ℂ) (m : ℤ) : ℂ := Complex.I * f m + derivativeCoefficients f m
def tangent (f : ℤ → ℂ) : P → ℂ := secondAxis (tangentCoefficients f)
def nonlinearArray (f : ℤ → ℂ) : P → ℂ :=
  Complex.I • remainder f + convolution (linear f) (tangent f) + convolution (remainder f) (tangent f)
def velocityCoefficients (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  ((-ε / Real.pi : ℝ) : ℂ) • TwoAngleVelocityRow.coefficients (nonlinearArray f)

theorem pairNorm_nonneg (ρ : ℝ) (k : ℕ) (F : P → ℂ) : 0 ≤ pairWienerNorm ρ k F :=
  tsum_nonneg (fun p => mul_nonneg (pairWeight_pos ρ k p).le (norm_nonneg _))

theorem pair_smul (ρ : ℝ) (k : ℕ) (c : ℂ) (F : P → ℂ)
    (hF : Summable (fun p => pairWeight ρ k p * ‖F p‖)) :
    Summable (fun p => pairWeight ρ k p * ‖(c • F) p‖) ∧
      pairWienerNorm ρ k (c • F) = ‖c‖ * pairWienerNorm ρ k F := by
  refine ⟨?_, ?_⟩
  · apply (hF.mul_left ‖c‖).congr
    intro p
    simp only [Pi.smul_apply, norm_smul]
    ring
  · simpa only [Pi.smul_apply, smul_eq_mul, coefficientNorm, pairWienerNorm] using
      coefficientNorm_const_mul (pairWeight ρ k) c F

theorem pair_add (ρ : ℝ) (k : ℕ) (F G : P → ℂ)
    (hF : Summable (fun p => pairWeight ρ k p * ‖F p‖))
    (hG : Summable (fun p => pairWeight ρ k p * ‖G p‖)) :
    Summable (fun p => pairWeight ρ k p * ‖(F + G) p‖) ∧
      pairWienerNorm ρ k (F + G) ≤ pairWienerNorm ρ k F + pairWienerNorm ρ k G :=
  weighted_add (pairWeight ρ k) (fun p => (pairWeight_pos ρ k p).le) F G hF hG

theorem half_pair_bound (ρ : ℝ) (k : ℕ) {F G : P → ℂ}
    (hF : Summable (fun p => pairWeight ρ k p * ‖F p‖))
    (hG : Summable (fun p => pairWeight ρ k p * ‖G p‖)) {B : ℝ}
    (hFB : pairWienerNorm ρ k F ≤ B) (hGB : pairWienerNorm ρ k G ≤ B) :
    Summable (fun p => pairWeight ρ k p * ‖((1 / 2 : ℂ) • (F + G)) p‖) ∧
      pairWienerNorm ρ k ((1 / 2 : ℂ) • (F + G)) ≤ B := by
  have ha := pair_add ρ k F G hF hG
  have hs := pair_smul ρ k (1 / 2 : ℂ) (F + G) ha.1
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  have hc : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hc]
  linarith only [ha.2, hFB, hGB]

theorem linear_bound (ρ : ℝ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k + 1) m * ‖f m‖)) :
    Summable (fun p => pairWeight ρ k p * ‖linear f p‖) ∧
      pairWienerNorm ρ k (linear f) ≤ wienerNorm ρ (k + 1) f := by
  have hp := plus_bound ρ k f hf
  have hm := minus_bound ρ k f hf
  exact half_pair_bound ρ k hp.1 hm.1 hp.2 hm.2

theorem log_pair_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {F : P → ℂ}
    (hF : Summable (fun p => pairWeight ρ 1 p * ‖F p‖))
    (hsmall : pairWienerNorm ρ 0 F ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖logRemainder F p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖logRemainder F p‖) ∧
      pairWienerNorm ρ 0 (logRemainder F) ≤ 2 * pairWienerNorm ρ 0 F ^ 2 ∧
      pairWienerNorm ρ 1 (logRemainder F) ≤ 2 * pairWienerNorm ρ 0 F * pairWienerNorm ρ 1 F := by
  obtain ⟨G, hG0, hG1, hb0, hb1, he⟩ := pair_log_remainder hρ F hF hsmall
  have heq : G = logRemainder F := funext (fun p => (he p).2)
  rw [heq] at hG0 hG1 hb0 hb1
  exact ⟨hG0, hG1, hb0, hb1⟩

theorem secondAxis_weighted (ρ : ℝ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun p => pairWeight ρ k p * ‖secondAxis f p‖) ∧
      pairWienerNorm ρ k (secondAxis f) = wienerNorm ρ k f := by
  have hswap (p : P) : pairWeight ρ k p.swap = pairWeight ρ k p := by
    simp only [pairWeight, Prod.fst_swap, Prod.snd_swap, add_comm, add_left_comm]
  have heq (p : P) : firstAxis f p.swap = secondAxis f p := by
    simp only [firstAxis, secondAxis, Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hFirst := TwoAngleVelocityRow.firstAxis_weighted ρ k hf
  have hs := hFirst.1.comp_injective Prod.swap_injective
  have hnorm := (Equiv.prodComm ℤ ℤ).tsum_eq (fun p => pairWeight ρ k p * ‖firstAxis f p‖)
  simp only [Function.comp_def, hswap, heq] at hs
  refine ⟨hs, ?_⟩
  have hh : pairWienerNorm ρ k (secondAxis f) = pairWienerNorm ρ k (firstAxis f) := by
    simpa only [pairWienerNorm, Equiv.prodComm_apply, hswap, heq] using hnorm
  exact hh.trans hFirst.2

theorem norm_tangentCoefficients (f : ℤ → ℂ) (m : ℤ) :
    ‖tangentCoefficients f m‖ = |(m : ℝ) + 1| * ‖f m‖ := by
  have heq : tangentCoefficients f m = Complex.I * (((m : ℝ) + 1 : ℝ) : ℂ) * f m := by
    simp only [tangentCoefficients, derivativeCoefficients, Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [heq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem tangentCoefficients_bound (ρ : ℝ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k + 1) m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖tangentCoefficients f m‖) ∧
      wienerNorm ρ k (tangentCoefficients f) ≤ wienerNorm ρ (k + 1) f := by
  have hb (m : ℤ) : weight ρ k m * ‖tangentCoefficients f m‖ ≤ weight ρ (k + 1) m * ‖f m‖ := by
    rw [norm_tangentCoefficients]
    calc
      _ ≤ weight ρ k m * ((1 + |(m : ℝ)|) * ‖f m‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((abs_add_le (m : ℝ) 1).trans_eq (by rw [abs_one]; ring)) (norm_nonneg _)) (weight_pos ρ k m).le
      _ = _ := by unfold weight; rw [pow_succ]; ring
  have hs := hf.of_nonneg_of_le
    (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)) hb
  exact ⟨hs, Summable.tsum_le_tsum hb hs hf⟩

theorem tangent_bound (ρ : ℝ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k + 1) m * ‖f m‖)) :
    Summable (fun p => pairWeight ρ k p * ‖tangent f p‖) ∧
      pairWienerNorm ρ k (tangent f) ≤ wienerNorm ρ (k + 1) f := by
  have hs := tangentCoefficients_bound ρ k hf
  have hAxis := secondAxis_weighted ρ k hs.1
  exact ⟨hAxis.1, hAxis.2.trans_le hs.2⟩

theorem log_pair_bounds_of_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {F : P → ℂ}
    (hF : Summable (fun p => pairWeight ρ 1 p * ‖F p‖)) {A B : ℝ}
    (hA : pairWienerNorm ρ 0 F ≤ A) (hB : pairWienerNorm ρ 1 F ≤ B) (hsmall : A ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖logRemainder F p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖logRemainder F p‖) ∧
      pairWienerNorm ρ 0 (logRemainder F) ≤ 2 * A ^ 2 ∧
      pairWienerNorm ρ 1 (logRemainder F) ≤ 2 * A * B := by
  have hh := log_pair_bounds hρ hF (hA.trans hsmall)
  have hA0 := (pairNorm_nonneg ρ 0 F).trans hA
  have hp0 := pow_le_pow_left₀ (pairNorm_nonneg ρ 0 F) hA 2
  have hp1 := mul_le_mul hA hB (pairNorm_nonneg ρ 1 F) hA0
  refine ⟨hh.1, hh.2.1, ?_, ?_⟩
  · exact hh.2.2.1.trans (mul_le_mul_of_nonneg_left hp0 (by norm_num))
  · have hb := mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [hh.2.2.2, hb]

theorem remainder_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖remainder f p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖remainder f p‖) ∧
      pairWienerNorm ρ 0 (remainder f) ≤ 2 * wienerNorm ρ 1 f ^ 2 ∧
      pairWienerNorm ρ 1 (remainder f) ≤ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hp0 := plus_bound ρ 0 f hf1
  have hp1 := plus_bound ρ 1 f hf
  have hm0 := minus_bound ρ 0 f hf1
  have hm1 := minus_bound ρ 1 f hf
  have hP := log_pair_bounds_of_bound hρ hp1.1 hp0.2 hp1.2 hsmall
  have hM := log_pair_bounds_of_bound hρ hm1.1 hm0.2 hm1.2 hsmall
  have h0 := half_pair_bound ρ 0 hP.1 hM.1 hP.2.2.1 hM.2.2.1
  have h1 := half_pair_bound ρ 1 hP.2.1 hM.2.1 hP.2.2.2 hM.2.2.2
  exact ⟨h0.1, h1.1, h0.2, h1.2⟩

theorem three_term_bounds {ρ A D : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hsmall : A ≤ 1 / 2) (R L Q : P → ℂ)
    (hR0 : Summable (fun p => pairWeight ρ 0 p * ‖R p‖))
    (hR1 : Summable (fun p => pairWeight ρ 1 p * ‖R p‖))
    (hL0 : Summable (fun p => pairWeight ρ 0 p * ‖L p‖))
    (hL1 : Summable (fun p => pairWeight ρ 1 p * ‖L p‖))
    (hQ0 : Summable (fun p => pairWeight ρ 0 p * ‖Q p‖))
    (hQ1 : Summable (fun p => pairWeight ρ 1 p * ‖Q p‖))
    (hR0b : pairWienerNorm ρ 0 R ≤ 2 * A ^ 2)
    (hR1b : pairWienerNorm ρ 1 R ≤ 2 * A * D)
    (hL0b : pairWienerNorm ρ 0 L ≤ A) (hL1b : pairWienerNorm ρ 1 L ≤ D)
    (hQ0b : pairWienerNorm ρ 0 Q ≤ A) (hQ1b : pairWienerNorm ρ 1 Q ≤ D) :
    let F := Complex.I • R + convolution L Q + convolution R Q
    Summable (fun p => pairWeight ρ 0 p * ‖F p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖F p‖) ∧
      pairWienerNorm ρ 0 F ≤ 4 * A ^ 2 ∧ pairWienerNorm ρ 1 F ≤ 6 * A * D := by
  dsimp only
  have hI0 := pair_smul ρ 0 Complex.I R hR0
  have hI1 := pair_smul ρ 1 Complex.I R hR1
  simp only [Complex.norm_I, one_mul] at hI0 hI1
  have hLQ0 := pair_zero_convolution hρ L Q hL0 hQ0
  have hLQ1 := pair_one_convolution hρ L Q hL1 hQ1
  have hRQ0 := pair_zero_convolution hρ R Q hR0 hQ0
  have hRQ1 := pair_one_convolution hρ R Q hR1 hQ1
  have ha0 := pair_add ρ 0 _ _ hI0.1 hLQ0.1
  have ha1 := pair_add ρ 1 _ _ hI1.1 hLQ1.1
  have hs0 := pair_add ρ 0 _ _ ha0.1 hRQ0.1
  have hs1 := pair_add ρ 1 _ _ ha1.1 hRQ1.1
  have hb0 : pairWienerNorm ρ 0 (Complex.I • R + convolution L Q + convolution R Q) ≤
      pairWienerNorm ρ 0 R + pairWienerNorm ρ 0 L * pairWienerNorm ρ 0 Q +
        pairWienerNorm ρ 0 R * pairWienerNorm ρ 0 Q := by
    calc
      _ ≤ pairWienerNorm ρ 0 (Complex.I • R + convolution L Q) + pairWienerNorm ρ 0 (convolution R Q) := hs0.2
      _ ≤ (pairWienerNorm ρ 0 (Complex.I • R) + pairWienerNorm ρ 0 (convolution L Q)) +
          pairWienerNorm ρ 0 (convolution R Q) := add_le_add ha0.2 le_rfl
      _ ≤ _ := by rw [hI0.2]; exact add_le_add (add_le_add le_rfl hLQ0.2) hRQ0.2
  have hb1 : pairWienerNorm ρ 1 (Complex.I • R + convolution L Q + convolution R Q) ≤
      pairWienerNorm ρ 1 R +
        (pairWienerNorm ρ 1 L * pairWienerNorm ρ 0 Q + pairWienerNorm ρ 0 L * pairWienerNorm ρ 1 Q) +
        (pairWienerNorm ρ 1 R * pairWienerNorm ρ 0 Q + pairWienerNorm ρ 0 R * pairWienerNorm ρ 1 Q) := by
    calc
      _ ≤ pairWienerNorm ρ 1 (Complex.I • R + convolution L Q) + pairWienerNorm ρ 1 (convolution R Q) := hs1.2
      _ ≤ (pairWienerNorm ρ 1 (Complex.I • R) + pairWienerNorm ρ 1 (convolution L Q)) +
          pairWienerNorm ρ 1 (convolution R Q) := add_le_add ha1.2 le_rfl
      _ ≤ _ := by rw [hI1.2]; exact add_le_add (add_le_add le_rfl hLQ1.2) hRQ1.2
  have hLQ0b := mul_le_mul hL0b hQ0b (pairNorm_nonneg ρ 0 Q) hA
  have hRQ0b := mul_le_mul hR0b hQ0b (pairNorm_nonneg ρ 0 Q) (by positivity : 0 ≤ 2 * A ^ 2)
  have hLQ10b := mul_le_mul hL1b hQ0b (pairNorm_nonneg ρ 0 Q) hD
  have hLQ01b := mul_le_mul hL0b hQ1b (pairNorm_nonneg ρ 1 Q) hA
  have hRQ10b := mul_le_mul hR1b hQ0b (pairNorm_nonneg ρ 0 Q) (by positivity : 0 ≤ 2 * A * D)
  have hRQ01b := mul_le_mul hR0b hQ1b (pairNorm_nonneg ρ 1 Q) (by positivity : 0 ≤ 2 * A ^ 2)
  have hSmall0 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg A)
  have hSmall1 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hA hD)
  refine ⟨hs0.1, hs1.1, ?_, ?_⟩
  · nlinarith only [hb0, hR0b, hLQ0b, hRQ0b, hSmall0]
  · nlinarith only [hb1, hR1b, hLQ10b, hLQ01b, hRQ10b, hRQ01b, hSmall1]

theorem weighted_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖nonlinearArray f p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖nonlinearArray f p‖) ∧
      pairWienerNorm ρ 0 (nonlinearArray f) ≤ 4 * wienerNorm ρ 1 f ^ 2 ∧
      pairWienerNorm ρ 1 (nonlinearArray f) ≤ 6 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hL0 := linear_bound ρ 0 hf1
  have hL1 := linear_bound ρ 1 hf
  have hQ0 := tangent_bound ρ 0 hf1
  have hQ1 := tangent_bound ρ 1 hf
  have hR := remainder_bounds hρ hf hsmall
  have hE1 : 0 ≤ wienerNorm ρ 1 f := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ _ m).le (norm_nonneg _))
  have hE2 : 0 ≤ wienerNorm ρ 2 f := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ _ m).le (norm_nonneg _))
  exact three_term_bounds hρ hE1 hE2 hsmall (remainder f) (linear f) (tangent f)
    hR.1 hR.2.1 hL0.1 hL1.1 hQ0.1 hQ1.1 hR.2.2.1 hR.2.2.2 hL0.2 hL1.2 hQ0.2 hQ1.2

theorem normalized_row_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (ε : ℝ) {F : P → ℂ}
    (hF : Summable (fun p => pairWeight ρ k p * ‖F p‖)) :
    Summable (fun m => weight ρ k m * ‖((((-ε / Real.pi : ℝ) : ℂ) • TwoAngleVelocityRow.coefficients F) m)‖) ∧
      wienerNorm ρ k (((-ε / Real.pi : ℝ) : ℂ) • TwoAngleVelocityRow.coefficients F) ≤
        2 * |ε| * pairWienerNorm ρ k F := by
  let c : ℂ := ((-ε / Real.pi : ℝ) : ℂ)
  have hrow := TwoAngleVelocityRow.coefficients_weighted_bound hρ k hF
  have hs : Summable (fun m => weight ρ k m * ‖(c • TwoAngleVelocityRow.coefficients F) m‖) := by
    apply (hrow.1.mul_left ‖c‖).congr
    intro m
    simp only [Pi.smul_apply, norm_smul]
    ring
  have hn : wienerNorm ρ k (c • TwoAngleVelocityRow.coefficients F) =
      ‖c‖ * wienerNorm ρ k (TwoAngleVelocityRow.coefficients F) := by
    simpa only [Pi.smul_apply, smul_eq_mul, coefficientNorm, wienerNorm] using
      coefficientNorm_const_mul (weight ρ k) c (TwoAngleVelocityRow.coefficients F)
  have hc : ‖c‖ = |ε| / Real.pi := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos Real.pi_pos]
  refine ⟨hs, ?_⟩
  change wienerNorm ρ k (c • TwoAngleVelocityRow.coefficients F) ≤ _
  rw [hn, hc]
  calc
    _ ≤ (|ε| / Real.pi) * (2 * Real.pi * pairWienerNorm ρ k F) :=
      mul_le_mul_of_nonneg_left hrow.2 (div_nonneg (abs_nonneg ε) Real.pi_pos.le)
    _ = _ := by field_simp

theorem velocity_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hsmall : wienerNorm ρ 1 f ≤ 1 / 2) (ε : ℝ) :
    Summable (fun m => weight ρ 0 m * ‖velocityCoefficients ε f m‖) ∧
      Summable (fun m => weight ρ 1 m * ‖velocityCoefficients ε f m‖) ∧
      wienerNorm ρ 0 (velocityCoefficients ε f) ≤ 8 * |ε| * wienerNorm ρ 1 f ^ 2 ∧
      wienerNorm ρ 1 (velocityCoefficients ε f) ≤ 12 * |ε| * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have hN := weighted_bounds hρ hf hsmall
  have hV0 := normalized_row_bound hρ 0 ε hN.1
  have hV1 := normalized_row_bound hρ 1 ε hN.2.1
  refine ⟨hV0.1, hV1.1, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hN.2.2.1 (by positivity : 0 ≤ 2 * |ε|)
    exact (hV0.2.trans hh).trans_eq (by ring)
  · have hh := mul_le_mul_of_nonneg_left hN.2.2.2 (by positivity : 0 ≤ 2 * |ε|)
    exact (hV1.2.trans hh).trans_eq (by ring)

end EulerLean.Patch.RegularLogRemainderVelocity
