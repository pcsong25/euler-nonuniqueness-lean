import EulerLean.Patch.WienerConvolution
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Lean.Elab.Tactic.Omega

/-!
# Actual Laurent divided differences and weighted infinite coefficient bounds

Source: PDF page83. The off-diagonal quotient
(z*z^m-w*w^m)/(z-w) has the displayed finite Laurent sums: m+1 terms for
m>=0, zero for m=-1, and -m-1 terms for m<=-2. The negative exponents and
minus sign agree with the manuscript. Their total absolute degree is
exactly |m|. Reflecting the input and both angles gives T-minus.

The explicit two-angle coefficient layout is proved on single modes.
For arbitrary coefficients, each sum-frequency row is genuinely finite;
its weighted norm is bounded by (1+|m|) times the source weight. Actual
summability of the output is derived from weighted input summability by
the primary nonnegative partition theorem BEFORE infinite norm comparison.
The result is ||T-plus f||_(rho,k), ||T-minus f||_(rho,k) <= ||f||_(rho,k+1).
The argument preserves degree and therefore works for every real rho.

Off-diagonal quotient identities never assert a totalized 0/0 value on
the diagonal. Reconstructing the infinite coefficient series as the actual
continuous divided difference, and the contour Frechet linearization,
remain separate. No operator bound or contour PDE is supplied as a hypothesis.
-/

noncomputable section
namespace EulerLean.Patch.WienerDividedDifference
open Set Finset CircularMultiplier WienerConvolution
open scoped Topology

def plusCoefficients (f : ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then f (p.1 + p.2)
  else if p.1 < 0 ∧ p.2 < 0 then -f (p.1 + p.2) else 0

def rowInterval (m : ℤ) : Finset ℤ := Icc (min m 0) (max m 0)

theorem pairWeight_same_sign (ρ : ℝ) (k : ℕ) (p : ℤ × ℤ)
    (hp : (0 ≤ p.1 ∧ 0 ≤ p.2) ∨ (p.1 < 0 ∧ p.2 < 0)) :
    pairWeight ρ k p = weight ρ k (p.1 + p.2) := by
  have he : |(p.1 : ℝ)| + |(p.2 : ℝ)| = |((p.1 + p.2 : ℤ) : ℝ)| := by
    rw [Int.cast_add]
    rcases hp with hp | hp
    · have ha : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
      have hb : (0 : ℝ) ≤ p.2 := by exact_mod_cast hp.2
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    · have ha : (p.1 : ℝ) ≤ 0 := by exact_mod_cast hp.1.le
      have hb : (p.2 : ℝ) ≤ 0 := by exact_mod_cast hp.2.le
      rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb), neg_add]
  unfold pairWeight weight
  rw [add_assoc 1, he]

theorem weighted_plus_entry (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ) (p : ℤ × ℤ) :
    pairWeight ρ k p * ‖plusCoefficients f p‖ ≤
      weight ρ k (p.1 + p.2) * ‖f (p.1 + p.2)‖ := by
  unfold plusCoefficients
  split_ifs with hp hn
  · rw [pairWeight_same_sign ρ k p (Or.inl hp)]
  · rw [norm_neg, pairWeight_same_sign ρ k p (Or.inr hn)]
  · simp only [norm_zero, mul_zero]
    exact mul_nonneg (weight_pos ρ k _).le (norm_nonneg _)

theorem plus_row_zero (f : ℤ → ℂ) (m a : ℤ) (ha : a ∉ rowInterval m) :
    plusCoefficients f (a, m - a) = 0 := by
  have hnot : ¬(min m 0 ≤ a ∧ a ≤ max m 0) := by simpa only [rowInterval, Finset.mem_Icc] using ha
  unfold plusCoefficients
  split_ifs with hp hn
  · dsimp only at hp
    omega
  · dsimp only at hn
    omega
  · rfl

theorem card_rowInterval (m : ℤ) : ((rowInterval m).card : ℝ) = 1 + |(m : ℝ)| := by
  have hcard : ((rowInterval m).card : ℤ) = 1 + |m| := by
    rw [rowInterval, Int.card_Icc_of_le (min m 0) (max m 0) (by omega : min m 0 ≤ max m 0 + 1)]
    by_cases hm : 0 ≤ m
    · rw [min_eq_right hm, max_eq_left hm, abs_of_nonneg hm]
      ring
    · have hm' := (not_le.mp hm).le
      rw [min_eq_left hm', max_eq_right hm', abs_of_nonpos hm']
      ring
  exact_mod_cast hcard

theorem summable_weighted_row (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ) (m : ℤ) :
    Summable (fun a : ℤ => pairWeight ρ k (a, m - a) * ‖plusCoefficients f (a, m - a)‖) := by
  apply summable_of_ne_finset_zero (s := rowInterval m)
  intro a ha
  rw [plus_row_zero f m a ha, norm_zero, mul_zero]

theorem weighted_row_bound (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ) (m : ℤ) :
    (∑' a : ℤ, pairWeight ρ k (a, m - a) * ‖plusCoefficients f (a, m - a)‖) ≤
      weight ρ (k + 1) m * ‖f m‖ := by
  rw [tsum_eq_sum (s := rowInterval m) (fun a ha => by
    rw [plus_row_zero f m a ha, norm_zero, mul_zero])]
  calc
    _ ≤ ∑ a ∈ rowInterval m, weight ρ k m * ‖f m‖ := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [add_sub_cancel] using weighted_plus_entry ρ k f (a, m - a)
    _ = (1 + |(m : ℝ)|) * (weight ρ k m * ‖f m‖) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_rowInterval]
    _ = _ := by unfold weight; rw [pow_succ]; ring


def sumFiberEquiv (m : ℤ) : ℤ ≃ {p : ℤ × ℤ | p.1 + p.2 = m} where
  toFun a := ⟨(a, m - a), by simp⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp only
      have hp : p.1.1 + p.1.2 = m := p.2
      omega

theorem plus_bound (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ)
    (hf : Summable (fun m : ℤ => weight ρ (k + 1) m * ‖f m‖)) :
    Summable (fun p : ℤ × ℤ => pairWeight ρ k p * ‖plusCoefficients f p‖) ∧
      pairWienerNorm ρ k (plusCoefficients f) ≤ wienerNorm ρ (k + 1) f := by
  let F : ℤ × ℤ → ℝ := fun p => pairWeight ρ k p * ‖plusCoefficients f p‖
  have hF (p : ℤ × ℤ) : 0 ≤ F p := mul_nonneg (pairWeight_pos ρ k p).le (norm_nonneg _)
  have hrow (m : ℤ) : Summable (fun p : {p : ℤ × ℤ | p.1 + p.2 = m} => F p.1) := by
    exact (Equiv.summable_iff (f := fun p : {p : ℤ × ℤ | p.1 + p.2 = m} => F p.1)
      (sumFiberEquiv m)).mp (summable_weighted_row ρ k f m)
  have hbound (m : ℤ) : (∑' p : {p : ℤ × ℤ | p.1 + p.2 = m}, F p.1) ≤
      weight ρ (k + 1) m * ‖f m‖ := by
    rw [← (sumFiberEquiv m).tsum_eq (fun p : {p : ℤ × ℤ | p.1 + p.2 = m} => F p.1)]
    exact weighted_row_bound ρ k f m
  have hsum := hf.of_nonneg_of_le
    (fun m => tsum_nonneg (fun p : {p : ℤ × ℤ | p.1 + p.2 = m} => hF p.1)) hbound
  have htot : Summable F := (summable_partition (s := fun m : ℤ =>
    {p : ℤ × ℤ | p.1 + p.2 = m}) hF
    (fun p : ℤ × ℤ => show ∃! m : ℤ, p ∈ {p : ℤ × ℤ | p.1 + p.2 = m} from
      ⟨p.1 + p.2, rfl, fun _ h => h.symm⟩)).mpr ⟨hrow, hsum⟩
  refine ⟨htot, ?_⟩
  have hh := htot.hasSum.tsum_fiberwise (fun p : ℤ × ℤ => p.1 + p.2)
  change (∑' p : ℤ × ℤ, F p) ≤ ∑' m : ℤ, weight ρ (k + 1) m * ‖f m‖
  rw [← hh.tsum_eq]
  exact Summable.tsum_le_tsum hbound hsum hf


def reflection (f : ℤ → ℂ) (m : ℤ) : ℂ := f (-m)
def minusCoefficients (f : ℤ → ℂ) (p : ℤ × ℤ) : ℂ := plusCoefficients (reflection f) (-p)

theorem weight_reflection (ρ : ℝ) (k : ℕ) (m : ℤ) : weight ρ k (-m) = weight ρ k m := by
  simp only [weight, Int.cast_neg, abs_neg]

theorem pairWeight_reflection (ρ : ℝ) (k : ℕ) (p : ℤ × ℤ) :
    pairWeight ρ k (-p) = pairWeight ρ k p := by
  simp only [pairWeight, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, abs_neg]

theorem norm_reflection (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ) :
    wienerNorm ρ k (reflection f) = wienerNorm ρ k f := by
  have h := (Equiv.neg ℤ).tsum_eq (fun m => weight ρ k m * ‖f m‖)
  simpa only [Equiv.neg_apply, weight_reflection, reflection, wienerNorm] using h

theorem minus_bound (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ)
    (hf : Summable (fun m : ℤ => weight ρ (k + 1) m * ‖f m‖)) :
    Summable (fun p : ℤ × ℤ => pairWeight ρ k p * ‖minusCoefficients f p‖) ∧
      pairWienerNorm ρ k (minusCoefficients f) ≤ wienerNorm ρ (k + 1) f := by
  have href : Summable (fun m : ℤ => weight ρ (k + 1) m * ‖reflection f m‖) := by
    simpa only [Function.comp_def, weight_reflection, reflection] using hf.comp_injective neg_injective
  obtain ⟨hp, hb⟩ := plus_bound ρ k (reflection f) href
  have hs : Summable (fun p : ℤ × ℤ => pairWeight ρ k p * ‖minusCoefficients f p‖) := by
    simpa only [Function.comp_def, pairWeight_reflection, minusCoefficients] using hp.comp_injective neg_injective
  refine ⟨hs, ?_⟩
  have he := (Equiv.neg (ℤ × ℤ)).tsum_eq
    (fun p => pairWeight ρ k p * ‖plusCoefficients (reflection f) p‖)
  have hn : pairWienerNorm ρ k (minusCoefficients f) = pairWienerNorm ρ k (plusCoefficients (reflection f)) := by
    simpa only [Equiv.neg_apply, pairWeight_reflection, minusCoefficients, pairWienerNorm] using he
  rw [hn]
  exact hb.trans_eq (norm_reflection ρ (k + 1) f)


def dividedPlus (m : ℤ) (z w : ℂ) : ℂ := (z * z ^ m - w * w ^ m) / (z - w)

theorem dividedPlus_eq_succ (m : ℤ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    dividedPlus m z w = (z ^ (m + 1) - w ^ (m + 1)) / (z - w) := by
  unfold dividedPlus
  rw [zpow_add₀ hz, zpow_add₀ hw, zpow_one, zpow_one]
  ring

theorem dividedPlus_nonnegative (n : ℕ) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hne : z ≠ w) :
    dividedPlus (n : ℤ) z w = ∑ j ∈ range (n + 1), z ^ (n - j) * w ^ j := by
  rw [dividedPlus_eq_succ _ hz hw]
  have h := geom₂_sum (x := w) (y := z) hne.symm (n + 1)
  simp only [Nat.add_sub_cancel] at h
  have he : (w ^ (n + 1) - z ^ (n + 1)) / (w - z) =
      (z ^ (n + 1) - w ^ (n + 1)) / (z - w) := by
    rw [show w ^ (n + 1) - z ^ (n + 1) = -(z ^ (n + 1) - w ^ (n + 1)) by ring,
      show w - z = -(z - w) by ring, neg_div_neg_eq]
  rw [he] at h
  simp only [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dividedPlus_minus_one {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    dividedPlus (-1) z w = 0 := by
  rw [dividedPlus_eq_succ _ hz hw]
  simp only [neg_add_cancel, zpow_zero, sub_self, zero_div]

theorem negative_laurent_term (n j : ℕ) (hj : j ≤ n) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    (z * w)⁻¹ * ((z⁻¹) ^ j * (w⁻¹) ^ (n - j)) =
      z ^ (-1 - (j : ℤ)) * w ^ (-((n : ℤ) + 1) + j) := by
  have hzj : (z⁻¹) ^ j = z ^ (-(j : ℤ)) := by simp only [zpow_neg, zpow_natCast, inv_pow]
  have hwj : (w⁻¹) ^ (n - j) = w ^ (-((n - j : ℕ) : ℤ)) := by
    simp only [zpow_neg, zpow_natCast, inv_pow]
  rw [hzj, hwj, mul_inv_rev]
  calc
    _ = (z ^ (-1 : ℤ) * z ^ (-(j : ℤ))) *
        (w ^ (-1 : ℤ) * w ^ (-((n - j : ℕ) : ℤ))) := by
      simp only [zpow_neg_one]
      ring
    _ = z ^ (-1 - (j : ℤ)) * w ^ (-1 - ((n - j : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hz, ← zpow_add₀ hw]
      rfl
    _ = _ := by
      rw [Int.natCast_sub hj]
      congr 2
      ring

theorem negative_laurent_quotient (n : ℕ) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hne : z ≠ w) :
    (z ^ (-((n : ℤ) + 1)) - w ^ (-((n : ℤ) + 1))) / (z - w) =
      -(∑ j ∈ range (n + 1), z ^ (-1 - (j : ℤ)) * w ^ (-((n : ℤ) + 1) + j)) := by
  have hg := geom₂_sum (x := z⁻¹) (y := w⁻¹) (inv_injective.ne hne) (n + 1)
  simp only [Nat.add_sub_cancel] at hg
  have he : (∑ j ∈ range (n + 1), z ^ (-1 - (j : ℤ)) * w ^ (-((n : ℤ) + 1) + j)) =
      (z * w)⁻¹ * ∑ j ∈ range (n + 1), (z⁻¹) ^ j * (w⁻¹) ^ (n - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact (negative_laurent_term n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hz hw).symm
  rw [he, hg]
  have hne' : z - w ≠ 0 := sub_ne_zero.mpr hne
  simp only [zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
    zpow_natCast, inv_pow]
  field_simp [hz, hw, hne']
  ring

theorem dividedPlus_negative (n : ℕ) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hne : z ≠ w) :
    dividedPlus (-((n : ℤ) + 2)) z w =
      -(∑ j ∈ range (n + 1), z ^ (-1 - (j : ℤ)) * w ^ (-((n : ℤ) + 1) + j)) := by
  rw [dividedPlus_eq_succ _ hz hw]
  rw [show -((n : ℤ) + 2) + 1 = -((n : ℤ) + 1) by ring]
  exact negative_laurent_quotient n hz hw hne


def dividedMinus (m : ℤ) (z w : ℂ) : ℂ :=
  (z⁻¹ * z ^ m - w⁻¹ * w ^ m) / (z⁻¹ - w⁻¹)

theorem dividedMinus_reflection (m : ℤ) (z w : ℂ) :
    dividedMinus m z w = dividedPlus (-m) z⁻¹ w⁻¹ := by
  simp only [dividedMinus, dividedPlus, inv_zpow, zpow_neg, inv_inv]

theorem plus_single_minus_one (p : ℤ × ℤ) :
    plusCoefficients (Pi.single (-1) (1 : ℂ)) p = 0 := by
  classical
  unfold plusCoefficients
  split_ifs with hp hn
  · rw [Pi.single_eq_of_ne (by omega : p.1 + p.2 ≠ -1)]
  · rw [Pi.single_eq_of_ne (by omega : p.1 + p.2 ≠ -1), neg_zero]
  · rfl

theorem positive_mode_degree (n j : ℕ) (hj : j ≤ n) :
    |(((n : ℤ) - j : ℤ) : ℝ)| + |((j : ℤ) : ℝ)| = (n : ℝ) := by
  have hn : (0 : ℝ) ≤ n - j := by exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - j by omega)
  simp only [Int.cast_sub, Int.cast_natCast, abs_of_nonneg hn, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
  ring

theorem negative_mode_degree (n j : ℕ) (hj : j ≤ n) :
    |((-1 - (j : ℤ) : ℤ) : ℝ)| + |((-((n : ℤ) + 1) + j : ℤ) : ℝ)| = (n : ℝ) + 2 := by
  have ha : (-1 : ℝ) - j ≤ 0 := by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
  have hb : -((n : ℝ) + 1) + j ≤ 0 := by exact_mod_cast
    (show -((n : ℤ) + 1) + j ≤ 0 by omega)
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_natCast,
    abs_of_nonpos ha, abs_of_nonpos hb]
  ring


theorem plus_single_nonnegative (n : ℕ) (c : ℂ) (p : ℤ × ℤ) :
    plusCoefficients (Pi.single (n : ℤ) c) p =
      if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ) then c else 0 := by
  classical
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · unfold plusCoefficients
    rw [if_pos hp]
    by_cases he : p.1 + p.2 = (n : ℤ)
    · simp only [he, Pi.single_eq_same, hp.1, hp.2, and_self, ↓reduceIte]
    · rw [Pi.single_eq_of_ne he]
      simp only [he, and_false, if_false]
  · unfold plusCoefficients
    rw [if_neg hp]
    have hzero : ¬(0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ)) := by
      intro h
      exact hp ⟨h.1, h.2.1⟩
    rw [if_neg hzero]
    split_ifs with hn
    · rw [Pi.single_eq_of_ne (by omega : p.1 + p.2 ≠ (n : ℤ)), neg_zero]
    · rfl

theorem plus_single_negative (n : ℕ) (c : ℂ) (p : ℤ × ℤ) :
    plusCoefficients (Pi.single (-((n : ℤ) + 2)) c) p =
      if p.1 < 0 ∧ p.2 < 0 ∧ p.1 + p.2 = -((n : ℤ) + 2) then -c else 0 := by
  classical
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · unfold plusCoefficients
    rw [if_pos hp, Pi.single_eq_of_ne (by omega : p.1 + p.2 ≠ -((n : ℤ) + 2))]
    rw [if_neg (by omega)]
  · unfold plusCoefficients
    rw [if_neg hp]
    by_cases hn : p.1 < 0 ∧ p.2 < 0
    · rw [if_pos hn]
      by_cases he : p.1 + p.2 = -((n : ℤ) + 2)
      · simp only [he, Pi.single_eq_same, hn.1, hn.2, and_self, ↓reduceIte]
      · rw [Pi.single_eq_of_ne he, neg_zero]
        simp only [he, and_false, if_false]
    · rw [if_neg hn, if_neg (fun h => hn ⟨h.1, h.2.1⟩)]

end EulerLean.Patch.WienerDividedDifference
