/-
Source PDF84 area-coordinate inverse: a tame second-order product/power
estimate with smallness measured ONLY in the first-order Wiener norm.
Exact exponential/polynomial weight inequalities and genuine infinite
coefficient sums precede every bound; no higher-order smallness is assumed.
-/
import EulerLean.Patch.WienerNormalRemainder
import EulerLean.Patch.WienerLogSeries

noncomputable section
namespace EulerLean.Patch.WienerOrderTwoProduct
open CircularMultiplier WienerConvolution WienerNormalRemainder WienerLogSeries

theorem scalar_bound {ρ a b c : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (htri : c ≤ a + b) :
    (1+c)^2 * Real.exp (ρ*c) ≤
      ((1+a)^2 * Real.exp (ρ*a)) * ((1+b) * Real.exp (ρ*b)) +
        ((1+a) * Real.exp (ρ*a)) * ((1+b)^2 * Real.exp (ρ*b)) := by
  have he : Real.exp (ρ*c) ≤ Real.exp (ρ*a)*Real.exp (ρ*b) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hρ)
  have hp : (1+c)^2 ≤ (1+a)^2*(1+b)+(1+a)*(1+b)^2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+c)
      (by linarith only [htri] : 1+c ≤ 1+a+b) 2
    have hab := mul_nonneg ha hb
    have haab := mul_nonneg (sq_nonneg a) hb
    have habb := mul_nonneg ha (sq_nonneg b)
    nlinarith only [hpow,ha,hb,hab,haab,habb]
  calc
    _ ≤ ((1+a)^2*(1+b)+(1+a)*(1+b)^2) * (Real.exp (ρ*a)*Real.exp (ρ*b)) :=
      mul_le_mul hp he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem weight_product {ρ : ℝ} (hρ : 0 ≤ ρ) (m n : ℤ) :
    weight ρ 2 (m+n) ≤ weight ρ 2 m * weight ρ 1 n + weight ρ 1 m * weight ρ 2 n := by
  have ht : |((m+n : ℤ) : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ)| := by
    rw [Int.cast_add]
    exact abs_add_le _ _
  simpa only [weight, pow_one] using scalar_bound hρ (abs_nonneg (m : ℝ))
    (abs_nonneg (n : ℝ)) (abs_nonneg ((m+n : ℤ) : ℝ)) ht

theorem convolution_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖)) :
    Summable (fun m => weight ρ 2 m * ‖convolution f g m‖) ∧
      wienerNorm ρ 2 (convolution f g) ≤
        wienerNorm ρ 2 f * wienerNorm ρ 1 g + wienerNorm ρ 1 f * wienerNorm ρ 2 g := by
  exact (weighted_product_rule (weight ρ 1) (weight ρ 2) (WienerProjections.one_le_weight hρ 1)
    (fun m => (weight_pos ρ 2 m).le) (weight_product hρ) f g
    (summable_lower (k := 1) hf).1 hf (summable_lower (k := 1) hg).1 hg).2

theorem power_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (n : ℕ) :
    Summable (fun m => weight ρ 2 m * ‖coefficientPower f (n+1) m‖) ∧
      wienerNorm ρ 2 (coefficientPower f (n+1)) ≤
        (n+1 : ℝ) * wienerNorm ρ 2 f * wienerNorm ρ 1 f ^ n := by
  have h := power_bounds (weight ρ 1) (weight ρ 2) (WienerProjections.one_le_weight hρ 1)
    (order_step ρ 1) (WienerProjections.weight_submultiplicative hρ 1) (weight_product hρ) f hf n
  exact ⟨h.2.1,h.2.2.2⟩

end EulerLean.Patch.WienerOrderTwoProduct
