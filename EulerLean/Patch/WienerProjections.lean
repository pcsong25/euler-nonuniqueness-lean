import EulerLean.Patch.WeightedWienerAlgebra
import Mathlib.Analysis.Normed.Group.Indicator
import Lean.Elab.Tactic.Omega

/-!
# Actual Wiener projections and all-order source weight laws

Source: PDF page82, the zero/first-mode constraints (7.14). Indicator
masks act on the genuine complete weighted coefficient space. They are
complex-linear operators of norm at most one, commute with the physical
coefficient map, and are actual complementary projections. The low
projection is the finite sum of the masks at -1, 0 and 1; its complement
has exactly the source high frequencies |m|>=2.

For every nonnegative analytic radius and every natural derivative order,
the actual source weight (1+|m|)^k*exp(rho*|m|) is at least one and is
submultiplicative. The actual convolution therefore gives a bilinear
operator of norm at most one at EVERY such order, with its coefficient
identity proved through the existing genuinely summable convolution.

No low-mode fixed point, analytic chart, contour linearization or contour
solution is assumed or asserted by this foundational slice.
-/

noncomputable section
namespace EulerLean.Patch.WienerProjections
open Set WeightedWienerSpace CircularMultiplier
open scoped ENNReal

def mask (s : Set ℤ) (g : Space ℤ) : Space ℤ :=
  ⟨s.indicator (fun m => g m), (lp.memℓp g).mono' (fun m => norm_indicator_le_norm_self (fun m => g m) m)⟩

theorem mask_apply (s : Set ℤ) (g : Space ℤ) (m : ℤ) :
    mask s g m = s.indicator (fun m => g m) m := rfl

theorem norm_mask_le (s : Set ℤ) (g : Space ℤ) : ‖mask s g‖ ≤ ‖g‖ :=
  lp.norm_mono (by norm_num) (fun m => norm_indicator_le_norm_self (fun m => g m) m)

def maskLinear (s : Set ℤ) : Space ℤ →ₗ[ℂ] Space ℤ where
  toFun := mask s
  map_add' f g := by
    apply lp.ext
    funext m
    change s.indicator (fun m => f m + g m) m =
      s.indicator (fun m => f m) m + s.indicator (fun m => g m) m
    by_cases hm : m ∈ s <;> simp [hm]
  map_smul' c g := by
    apply lp.ext
    funext m
    change s.indicator (fun m => c * g m) m = c * s.indicator (fun m => g m) m
    by_cases hm : m ∈ s <;> simp [hm]

def operator (s : Set ℤ) : Space ℤ →L[ℂ] Space ℤ :=
  (maskLinear s).mkContinuous 1 (fun g => by
    change ‖mask s g‖ ≤ 1 * ‖g‖
    simpa only [one_mul] using norm_mask_le s g)

theorem operator_apply (s : Set ℤ) (g : Space ℤ) : operator s g = mask s g := rfl

theorem norm_operator_le (s : Set ℤ) : ‖operator s‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem coefficients_mask (w : ℤ → ℝ) (s : Set ℤ) (g : Space ℤ) :
    coefficients w (mask s g) = s.indicator (coefficients w g) := by
  funext m
  by_cases hm : m ∈ s <;> simp [coefficients, mask, hm]

theorem mask_inter (s t : Set ℤ) (g : Space ℤ) : mask s (mask t g) = mask (s ∩ t) g := by
  apply lp.ext
  funext m
  by_cases hs : m ∈ s <;> by_cases ht : m ∈ t <;> simp [mask, hs, ht]

theorem mask_idempotent (s : Set ℤ) (g : Space ℤ) : mask s (mask s g) = mask s g := by
  rw [mask_inter, inter_self]

theorem mask_compl_add (s : Set ℤ) (g : Space ℤ) : mask s g + mask sᶜ g = g := by
  apply lp.ext
  funext m
  change mask s g m + mask sᶜ g m = g m
  by_cases hm : m ∈ s <;> simp [mask, hm]

theorem mask_empty (g : Space ℤ) : mask ∅ g = 0 := by
  apply lp.ext
  funext m
  simp [mask]

theorem mask_compl_zero (s : Set ℤ) (g : Space ℤ) : mask s (mask sᶜ g) = 0 := by
  rw [mask_inter, inter_compl_self, mask_empty]

def lowSet : Set ℤ := {-1, 0, 1}
def low : Space ℤ →L[ℂ] Space ℤ := operator lowSet
def high : Space ℤ →L[ℂ] Space ℤ := operator lowSetᶜ
def zeroMode : Space ℤ →L[ℂ] Space ℤ := operator {0}
def positiveMode : Space ℤ →L[ℂ] Space ℤ := operator {1}
def negativeMode : Space ℤ →L[ℂ] Space ℤ := operator {-1}

theorem mem_high_iff (m : ℤ) : m ∈ lowSetᶜ ↔ 2 ≤ |(m : ℝ)| := by
  constructor
  · intro hm
    have hn : m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1 := by simpa only [lowSet, mem_compl_iff,
      mem_insert_iff, mem_singleton_iff, not_or] using hm
    have hc : m ≤ -2 ∨ 2 ≤ m := by omega
    rcases hc with hc | hc
    · have hR : (m : ℝ) ≤ -2 := by exact_mod_cast hc
      rw [abs_of_nonpos (by linarith only [hR] : (m : ℝ) ≤ 0)]
      linarith only [hR]
    · have hR : (2 : ℝ) ≤ m := by exact_mod_cast hc
      rw [abs_of_nonneg (by linarith only [hR] : (0 : ℝ) ≤ m)]
      exact hR
  · intro hm hn
    have he : m = -1 ∨ m = 0 ∨ m = 1 := by simpa only [lowSet, mem_insert_iff, mem_singleton_iff] using hn
    rcases he with rfl | rfl | rfl <;> norm_num at hm

theorem coefficients_low (w : ℤ → ℝ) (g : Space ℤ) :
    coefficients w (low g) = lowSet.indicator (coefficients w g) := coefficients_mask w lowSet g

theorem coefficients_high (w : ℤ → ℝ) (g : Space ℤ) (m : ℤ) :
    coefficients w (high g) m = if 2 ≤ |(m : ℝ)| then coefficients w g m else 0 := by
  rw [show high g = mask lowSetᶜ g from rfl, coefficients_mask]
  by_cases hm : m ∈ lowSetᶜ
  · simp only [indicator_of_mem hm, if_pos ((mem_high_iff m).mp hm)]
  · simp only [indicator_of_notMem hm, if_neg (fun h => hm ((mem_high_iff m).mpr h))]

theorem low_add_high (g : Space ℤ) : low g + high g = g := mask_compl_add lowSet g

theorem low_idempotent (g : Space ℤ) : low (low g) = low g := mask_idempotent lowSet g

theorem high_idempotent (g : Space ℤ) : high (high g) = high g := mask_idempotent lowSetᶜ g

theorem low_high_zero (g : Space ℤ) : low (high g) = 0 := mask_compl_zero lowSet g

theorem high_low_zero (g : Space ℤ) : high (low g) = 0 := by
  change mask lowSetᶜ (mask lowSet g) = 0
  simpa only [compl_compl] using mask_compl_zero lowSetᶜ g

theorem low_finite (g : Space ℤ) : low g = negativeMode g + zeroMode g + positiveMode g := by
  apply lp.ext
  funext m
  change mask lowSet g m = mask {-1} g m + mask {0} g m + mask {1} g m
  by_cases hn : m = -1
  · subst m
    simp [mask, lowSet]
  · by_cases hz : m = 0
    · subst m
      simp [mask, lowSet]
    · by_cases hp : m = 1
      · subst m
        simp [mask, lowSet]
      · simp [mask, lowSet, hn, hz, hp]

theorem norms_projections_le_one :
    ‖low‖ ≤ 1 ∧ ‖high‖ ≤ 1 ∧ ‖zeroMode‖ ≤ 1 ∧ ‖positiveMode‖ ≤ 1 ∧ ‖negativeMode‖ ≤ 1 :=
  ⟨norm_operator_le lowSet, norm_operator_le lowSetᶜ, norm_operator_le {0},
    norm_operator_le {1}, norm_operator_le {-1}⟩

theorem coefficients_singleton (w : ℤ → ℝ) (n : ℤ) (g : Space ℤ) :
    coefficients w (mask {n} g) = Pi.single n (coefficients w g n) := by
  classical
  funext m
  by_cases hm : m = n
  · subst m
    simp [coefficients, mask]
  · simp [coefficients, mask, hm]

theorem weight_zero (ρ : ℝ) (k : ℕ) : weight ρ k 0 = 1 := by simp [weight]

theorem one_le_weight {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (m : ℤ) : 1 ≤ weight ρ k m := by
  unfold weight
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [abs_nonneg (m : ℝ)]))
    (Real.one_le_exp_iff.mpr (mul_nonneg hρ (abs_nonneg _)))

theorem weight_submultiplicative {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (m n : ℤ) :
    weight ρ k (m + n) ≤ weight ρ k m * weight ρ k n := by
  have htri : |((m + n : ℤ) : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ)| := by
    rw [Int.cast_add]
    exact abs_add_le _ _
  have hb : 1 + |((m + n : ℤ) : ℝ)| ≤ (1 + |(m : ℝ)|) * (1 + |(n : ℝ)|) := by
    nlinarith only [htri, mul_nonneg (abs_nonneg (m : ℝ)) (abs_nonneg (n : ℝ))]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |((m + n : ℤ) : ℝ)|) hb k
  rw [mul_pow] at hp
  have he : Real.exp (ρ * |((m + n : ℤ) : ℝ)|) ≤
      Real.exp (ρ * |(m : ℝ)|) * Real.exp (ρ * |(n : ℝ)|) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hρ)
  unfold weight
  calc
    _ ≤ ((1 + |(m : ℝ)|) ^ k * (1 + |(n : ℝ)|) ^ k) *
        (Real.exp (ρ * |(m : ℝ)|) * Real.exp (ρ * |(n : ℝ)|)) :=
      mul_le_mul hp he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

def productOperator {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    Space ℤ →L[ℂ] Space ℤ →L[ℂ] Space ℤ :=
  WeightedWienerAlgebra.convolutionCLM (weight ρ k) (one_le_weight hρ k)
    (weight_submultiplicative hρ k)

theorem norm_productOperator_le {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) : ‖productOperator hρ k‖ ≤ 1 :=
  WeightedWienerAlgebra.norm_convolutionCLM_le _ _ _

theorem coefficients_productOperator {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (f g : Space ℤ) :
    coefficients (weight ρ k) (productOperator hρ k f g) =
      WienerConvolution.convolution (coefficients (weight ρ k) f) (coefficients (weight ρ k) g) :=
  WeightedWienerAlgebra.coefficients_convolutionCLM _ _ _ f g

end EulerLean.Patch.WienerProjections
