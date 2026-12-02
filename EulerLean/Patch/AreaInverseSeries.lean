/-
Actual coefficient-series candidate for sqrt(1+2H)-1, source PDF84.
Every term uses the primary binomial coefficient and genuine convolution
powers. W1 smallness E1<=1/8 gives actual weighted summability in BOTH
W1 and W2, scalar row summability, and summability of the term norms.
The remainder bounds are6E1^2 and16E1E2; the candidate bounds are2E1
and3E2. No W2 smallness is used. Geometric sums and the genuine complete
weighted space establish these conclusions before norms are compared.
This module proves only the candidate and bounds; its actual pointwise
square-root/inverse identity and area-chart construction are separate.
-/
import EulerLean.Patch.AreaInverseCoefficients

noncomputable section
namespace EulerLean.Patch.AreaInverseSeries
open CircularMultiplier WienerConvolution WienerNormalRemainder WienerLogSeries WienerLogDifference

def term (H : ℤ → ℂ) (n : ℕ) (m : ℤ) : ℂ :=
  AreaInverseCoefficients.coefficient (n+2)*coefficientPower H (n+2) m

def remainder (H : ℤ → ℂ) (m : ℤ) : ℂ := ∑' n, term H n m

def candidate (H : ℤ → ℂ) : ℤ → ℂ := H+remainder H

theorem term_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m*‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) (n : ℕ) :
    Summable (fun m => weight ρ 1 m*‖term H n m‖) ∧
      Summable (fun m => weight ρ 2 m*‖term H n m‖) ∧
      wienerNorm ρ 1 (term H n) ≤ 4*wienerNorm ρ 1 H^2*(1/4:ℝ)^n ∧
      wienerNorm ρ 2 (term H n) ≤
        4*wienerNorm ρ 1 H*wienerNorm ρ 2 H*((n+2:ℝ)*(1/4:ℝ)^n) := by
  have hp := power_bounds (weight ρ 1) (weight ρ 2) (WienerProjections.one_le_weight hρ 1)
    (order_step ρ 1) (WienerProjections.weight_submultiplicative hρ 1)
    (WienerOrderTwoProduct.weight_product hρ) H hH (n+1)
  have hE1 : 0 ≤ wienerNorm ρ 1 H := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
  have hE2 : 0 ≤ wienerNorm ρ 2 H := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
  have hsmall : 2*wienerNorm ρ 1 H ≤ 1/4 := by linarith only [hs]
  have hc := AreaInverseCoefficients.norm_coefficient_le (n+2)
  have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤2) hE1) hsmall n
  have hb2 : wienerNorm ρ 2 (coefficientPower H (n+2)) ≤
      (n+2:ℝ)*wienerNorm ρ 2 H*wienerNorm ρ 1 H^(n+1) := by
    simpa only [wienerNorm,coefficientNorm,Nat.cast_add,Nat.cast_one,Nat.add_assoc,add_assoc,one_add_one_eq_two] using! hp.2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · exact (hp.1.mul_left ‖AreaInverseCoefficients.coefficient (n+2)‖).congr
      (fun m => by simp only [term,norm_mul]; ring)
  · exact (hp.2.1.mul_left ‖AreaInverseCoefficients.coefficient (n+2)‖).congr
      (fun m => by simp only [term,norm_mul]; ring)
  · change coefficientNorm (weight ρ 1) (fun m => AreaInverseCoefficients.coefficient (n+2)*coefficientPower H (n+2) m) ≤ _
    rw [coefficientNorm_const_mul]
    have hpn : 0 ≤ wienerNorm ρ 1 (coefficientPower H (n+2)) :=
      tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
    calc
      _ ≤ (2:ℝ)^(n+2)*wienerNorm ρ 1 H^(n+2) :=
        mul_le_mul hc hp.2.2.1 hpn (by positivity)
      _ = 4*wienerNorm ρ 1 H^2*(2*wienerNorm ρ 1 H)^n := by
        rw [mul_pow,pow_add,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  · change coefficientNorm (weight ρ 2) (fun m => AreaInverseCoefficients.coefficient (n+2)*coefficientPower H (n+2) m) ≤ _
    rw [coefficientNorm_const_mul]
    have hpn : 0 ≤ wienerNorm ρ 2 (coefficientPower H (n+2)) :=
      tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
    calc
      _ ≤ (2:ℝ)^(n+2)*((n+2:ℝ)*wienerNorm ρ 2 H*wienerNorm ρ 1 H^(n+1)) :=
        mul_le_mul hc hb2 hpn (by positivity)
      _ = 4*wienerNorm ρ 1 H*wienerNorm ρ 2 H*(n+2:ℝ)*(2*wienerNorm ρ 1 H)^n := by
        rw [mul_pow,pow_add,pow_succ]
        ring
      _ ≤ 4*wienerNorm ρ 1 H*wienerNorm ρ 2 H*(n+2:ℝ)*(1/4:ℝ)^n :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring



theorem summable_term_norms {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m*‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) :
    Summable (fun n => wienerNorm ρ 1 (term H n)) ∧
      Summable (fun n => wienerNorm ρ 2 (term H n)) := by
  have hp := term_bounds hρ hH hs
  have hgeo : Summable (fun n : ℕ => (1/4:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnat : Summable (fun n : ℕ => (n:ℝ)*(1/4:ℝ)^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1/4:ℝ)‖<1)
  have hsum : Summable (fun n : ℕ => (n+2:ℝ)*(1/4:ℝ)^n) := by
    convert hnat.add (hgeo.mul_left 2) using 1
    funext n
    ring
  constructor
  · exact (hgeo.mul_left (4*wienerNorm ρ 1 H^2)).of_nonneg_of_le
      (fun n => tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _)))
      (fun n => (hp n).2.2.1)
  · exact (hsum.mul_left (4*wienerNorm ρ 1 H*wienerNorm ρ 2 H)).of_nonneg_of_le
      (fun n => tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _)))
      (fun n => (hp n).2.2.2)

theorem remainder_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m*‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) :
    Summable (fun m => weight ρ 1 m*‖remainder H m‖) ∧
      Summable (fun m => weight ρ 2 m*‖remainder H m‖) ∧
      wienerNorm ρ 1 (remainder H) ≤ 6*wienerNorm ρ 1 H^2 ∧
      wienerNorm ρ 2 (remainder H) ≤ 16*wienerNorm ρ 1 H*wienerNorm ρ 2 H ∧
      ∀ m, Summable (fun n => term H n m) := by
  have hp := term_bounds hρ hH hs
  have hgeo : HasSum (fun n : ℕ => (1/4:ℝ)^n) (4/3:ℝ) := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num) using 1; norm_num
  have hnat : HasSum (fun n : ℕ => (n:ℝ)*(1/4:ℝ)^n) (4/9:ℝ) := by
    convert! hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/4:ℝ)‖<1) using 1; norm_num
  have hsum : HasSum (fun n : ℕ => (n+2:ℝ)*(1/4:ℝ)^n) (28/9:ℝ) := by
    convert hnat.add (hgeo.mul_left 2) using 1
    · funext n; ring
    · norm_num
  obtain ⟨r1,hr1,hb1,hrows1⟩ := coefficient_series (weight ρ 1) (weight_pos ρ 1) (term H)
    (fun n => (hp n).1) (fun n => 4*wienerNorm ρ 1 H^2*(1/4:ℝ)^n)
    (hgeo.summable.mul_left _) (fun n => (hp n).2.2.1)
  obtain ⟨r2,hr2,hb2,hrows2⟩ := coefficient_series (weight ρ 2) (weight_pos ρ 2) (term H)
    (fun n => (hp n).2.1) (fun n => 4*wienerNorm ρ 1 H*wienerNorm ρ 2 H*((n+2:ℝ)*(1/4:ℝ)^n))
    (hsum.summable.mul_left _) (fun n => (hp n).2.2.2)
  have he1 : r1 = remainder H := funext (fun m => (hrows1 m).2)
  have he2 : r2 = remainder H := funext (fun m => (hrows2 m).2)
  rw [he1] at hr1 hb1
  rw [he2] at hr2 hb2
  rw [hgeo.summable.tsum_mul_left,hgeo.tsum_eq] at hb1
  rw [hsum.summable.tsum_mul_left,hsum.tsum_eq] at hb2
  have hE1 : 0 ≤ wienerNorm ρ 1 H :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
  have hE2 : 0 ≤ wienerNorm ρ 2 H :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
  refine ⟨hr1,hr2,?_,?_,fun m => (hrows1 m).1⟩
  · change wienerNorm ρ 1 (remainder H) ≤ _ at hb1
    nlinarith only [hb1,sq_nonneg (wienerNorm ρ 1 H)]
  · change wienerNorm ρ 2 (remainder H) ≤ _ at hb2
    nlinarith only [hb2,mul_nonneg hE1 hE2]

theorem candidate_sub (H : ℤ → ℂ) : candidate H-H = remainder H := by
  unfold candidate
  abel

theorem candidate_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {H : ℤ → ℂ}
    (hH : Summable (fun m => weight ρ 2 m*‖H m‖)) (hs : wienerNorm ρ 1 H ≤ 1/8) :
    Summable (fun m => weight ρ 1 m*‖candidate H m‖) ∧
      Summable (fun m => weight ρ 2 m*‖candidate H m‖) ∧
      wienerNorm ρ 1 (candidate H) ≤ 2*wienerNorm ρ 1 H ∧
      wienerNorm ρ 2 (candidate H) ≤ 3*wienerNorm ρ 2 H := by
  have hH1 := (summable_lower (k:=1) hH).1
  have hR := remainder_bounds hρ hH hs
  have hA1 := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) H (remainder H) hH1 hR.1
  have hA2 := weighted_add (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) H (remainder H) hH hR.2.1
  have hE1 : 0 ≤ wienerNorm ρ 1 H :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
  have hE2 : 0 ≤ wienerNorm ρ 2 H :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
  have hsmall1 := mul_le_mul_of_nonneg_right hs hE1
  have hsmall2 := mul_le_mul_of_nonneg_right hs hE2
  refine ⟨hA1.1,hA2.1,?_,?_⟩
  · have hb : wienerNorm ρ 1 (candidate H) ≤ wienerNorm ρ 1 H+6*wienerNorm ρ 1 H^2 :=
      (show wienerNorm ρ 1 (candidate H) ≤ wienerNorm ρ 1 H+wienerNorm ρ 1 (remainder H) by exact hA1.2).trans (add_le_add le_rfl hR.2.2.1)
    nlinarith only [hb,hsmall1,hE1]
  · have hb : wienerNorm ρ 2 (candidate H) ≤ wienerNorm ρ 2 H+16*wienerNorm ρ 1 H*wienerNorm ρ 2 H :=
      (show wienerNorm ρ 2 (candidate H) ≤ wienerNorm ρ 2 H+wienerNorm ρ 2 (remainder H) by exact hA2.2).trans (add_le_add le_rfl hR.2.2.2.1)
    nlinarith only [hb,hsmall2]

end EulerLean.Patch.AreaInverseSeries
