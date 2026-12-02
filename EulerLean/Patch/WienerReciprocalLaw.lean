import EulerLean.Patch.WienerReciprocalSeries
import EulerLean.Patch.WienerLogDifference

/-!
# The formal reciprocal resolvent law from actual Banach sums

The signed positive convolution powers are embedded into the genuine
complete weighted coefficient space. Their geometric norm majorant proves
summability before the bounded convolution map or coefficient maps commute
with the sum. The actual power recurrence and the primary one-term shift
formula give R(f)=-f-f*R(f) as an equality of coefficient arrays.

No pointwise reciprocal identity or Fourier-coefficient injectivity of
functions is assumed. Only the already proved injectivity of the actual
weighted-coordinate representation is used.
-/

noncomputable section
namespace EulerLean.Patch.WienerReciprocalLaw
open WeightedWienerSpace WeightedWienerAlgebra WienerConvolution WienerLogSeries
open WienerReciprocalSeries WienerLogDifference

variable {G : Type*} [AddMonoid G]

omit [AddMonoid G] in
theorem coefficients_neg (w : G → ℝ) (x : Space G) : coefficients w (-x) = -coefficients w x := by
  funext a
  exact (coefficientCLM w a).map_neg x

theorem resolvent (w : G → ℝ) (hw : ∀ a, 1 ≤ w a)
    (hprod : ∀ a b, w (a + b) ≤ w a * w b) (f : G → ℂ)
    (hf : Summable (fun a => w a * ‖f a‖)) (hsmall : coefficientNorm w f ≤ 1 / 2) :
    Summable (fun a => w a * ‖remainder f a‖) ∧
      remainder f = -f - convolution f (remainder f) := by
  have hw0 (a : G) : 0 ≤ w a := zero_le_one.trans (hw a)
  have hwpos (a : G) : 0 < w a := zero_lt_one.trans_le (hw a)
  have hfirst (a b : G) : w (a + b) ≤ w a * w b + w a * w b :=
    (hprod a b).trans (le_add_of_nonneg_right (mul_nonneg (hw0 a) (hw0 b)))
  have hp := power_bounds w w hw (fun _ => le_rfl) hprod hfirst f hf
  have ht := term_bounds w w hw (fun _ => le_rfl) hprod hfirst f hf hsmall
  let X : Space G := ofCoefficients hwpos f hf
  let P : ℕ → Space G := fun n => ofCoefficients hwpos (coefficientPower f (n + 1)) (hp n).1
  let A : ℕ → Space G := fun n => (-1 : ℂ) ^ (n + 1) • P n
  let B := convolutionCLM w hw hprod
  have hX : coefficients w X = f := coefficients_ofCoefficients _ _ _
  have hP (n : ℕ) : coefficients w (P n) = coefficientPower f (n + 1) := coefficients_ofCoefficients _ _ _
  have hA (n : ℕ) : coefficients w (A n) = term f n := by
    dsimp only [A]
    rw [coefficients_smul, hP]
    rfl
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hn : Summable (fun n => ‖A n‖) := by
    apply (hgeo.mul_left (coefficientNorm w f)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [norm_eq_weighted_sum hwpos, hA]
    exact (ht n).2.2.1
  have hs : Summable A := hn.of_norm
  let S : Space G := ∑' n, A n
  have hS : coefficients w S = remainder f := by
    funext a
    change coefficientCLM w a (∑' n, A n) = ∑' n, term f n a
    rw [(coefficientCLM w a).map_tsum hs]
    apply tsum_congr
    intro n
    exact congrFun (hA n) a
  have hP0 : P 0 = X := by
    apply coefficients_injective hwpos
    rw [hP, Nat.zero_add, coefficientPower_one, hX]
  have hPsucc (n : ℕ) : P (n + 1) = B X (P n) := by
    apply coefficients_injective hwpos
    rw [hP]
    change coefficientPower f (n + 1 + 1) = coefficients w (convolutionCLM w hw hprod X (P n))
    rw [coefficients_convolutionCLM, hX, hP]
    rfl
  have hA0 : A 0 = -X := by simp only [A, Nat.zero_add, pow_one, hP0, neg_one_smul]
  have hAsucc (n : ℕ) : A (n + 1) = -(B X (A n)) := by
    dsimp only [A]
    rw [hPsucc, map_smul, ← neg_smul]
    congr 1
    rw [pow_succ]
    ring
  have htail : HasSum (fun n => A (n + 1)) (-(B X S)) := by
    have hh := ((B X).hasSum hs.hasSum).neg
    convert! hh using 1
    funext n
    exact hAsucc n
  have hshift : HasSum (fun n => A (n + 1)) (S - A 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' (f := A) 1).mpr hs.hasSum
  have hres : S = -X - B X S := by
    have he := hshift.unique htail
    rw [hA0] at he
    exact sub_eq_iff_eq_add.mp he |>.trans (by abel)
  have hraw := congrArg (coefficients w) hres
  simp only [coefficients_sub, coefficients_neg, B, coefficients_convolutionCLM, hX, hS] at hraw
  refine ⟨?_, hraw⟩
  have hmem := summable_coefficients hwpos S
  rwa [hS] at hmem

end EulerLean.Patch.WienerReciprocalLaw
