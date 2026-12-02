import EulerLean.Patch.WienerDividedDifference
import Lean.Elab.Tactic.Omega

/-!
# Genuine regular-log linear coefficient cancellation

Source: PDF page83, the first-order regular logarithm in (7.15).
The explicit actual divided-difference coefficients at beta frequency -1
cancel for every nonzero output frequency. Their combined row is supported
only at a=0, where its value is the input coefficient f(-1).

Absolute summability of the combined row, including multiplication by any
phase sequence, is proved before its infinite sum is evaluated. Under the
source W1 input guard, each individual plus/minus row is also genuinely
absolutely summable before the two infinite sums are combined. The source
factors 2*pi, one half, and -epsilon/pi give exactly -I*epsilon*f(-1).

These are actual coefficient and sum identities. Identifying them with the
angular integral of a reconstructed divided difference remains a separate
Fourier reconstruction step; no contour derivative or PDE is assumed.
-/

noncomputable section
namespace EulerLean.Patch.RegularLogLinearCoefficient
open WienerDividedDifference WienerConvolution CircularMultiplier

def row (f : ℤ → ℂ) (a : ℤ) : ℂ :=
  plusCoefficients f (a, -1) + minusCoefficients f (a, -1)

theorem row_eq (f : ℤ → ℂ) (a : ℤ) : row f a = if a = 0 then f (-1) else 0 := by
  have he : -(-a + 1) = a + (-1 : ℤ) := by ring
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h0 : ¬0 ≤ a := not_le.mpr ha
    have h1 : 0 ≤ -a := by omega
    have h2 : a ≠ 0 := ne_of_lt ha
    simp only [row, plusCoefficients, minusCoefficients, reflection, Prod.fst_neg,
      Prod.snd_neg, neg_neg]
    norm_num [ha, ha.le, h0, h1, h2, he]
  · subst a
    simp [row, plusCoefficients, minusCoefficients, reflection]
  · have h0 : 0 ≤ a := ha.le
    have h1 : ¬a ≤ 0 := not_le.mpr ha
    have h2 : a ≠ 0 := ne_of_gt ha
    have h3 : ¬a < 0 := by omega
    simp [row, plusCoefficients, minusCoefficients, h0, h1, h2, h3]

theorem row_summable (f : ℤ → ℂ) : Summable (row f) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro a ha
  rw [row_eq, if_neg (by simpa only [Finset.mem_singleton] using ha)]

theorem row_norm_summable (f : ℤ → ℂ) : Summable (fun a => ‖row f a‖) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro a ha
  rw [row_eq, if_neg (by simpa only [Finset.mem_singleton] using ha), norm_zero]

theorem row_tsum (f : ℤ → ℂ) : (∑' a, row f a) = f (-1) := by
  have hs : HasSum (row f) (row f 0) := hasSum_single 0 (fun a ha => by rw [row_eq, if_neg ha])
  simpa only [row_eq, ↓reduceIte] using hs.tsum_eq

theorem row_mul_norm_summable (f χ : ℤ → ℂ) : Summable (fun a => ‖row f a * χ a‖) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro a ha
  rw [row_eq, if_neg (by simpa only [Finset.mem_singleton] using ha), zero_mul, norm_zero]

theorem row_mul_tsum (f χ : ℤ → ℂ) : (∑' a, row f a * χ a) = f (-1) * χ 0 := by
  have hs : HasSum (fun a => row f a * χ a) (row f 0 * χ 0) :=
    hasSum_single 0 (fun a ha => by rw [row_eq, if_neg ha, zero_mul])
  simpa only [row_eq, ↓reduceIte] using hs.tsum_eq

theorem individual_rows_summable {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℤ → ℂ)
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) :
    Summable (fun a : ℤ => ‖plusCoefficients f (a, -1)‖) ∧
      Summable (fun a : ℤ => ‖minusCoefficients f (a, -1)‖) := by
  have hrow (g : ℤ × ℤ → ℂ) (hg : Summable (fun p => pairWeight ρ 0 p * ‖g p‖)) :
      Summable (fun a : ℤ => ‖g (a, -1)‖) := by
    have hs := hg.comp_injective (show Function.Injective (fun a : ℤ => (a, (-1 : ℤ))) from
      fun _ _ h => congrArg Prod.fst h)
    have hs' : Summable (fun a : ℤ => pairWeight ρ 0 (a, -1) * ‖g (a, -1)‖) := by
      simpa only [Function.comp_def] using hs
    apply hs'.of_nonneg_of_le (fun a => norm_nonneg _)
    intro a
    exact le_mul_of_one_le_left (norm_nonneg _) ((pair_weight_laws hρ).1 (a, -1))
  exact ⟨hrow _ (plus_bound ρ 0 f hf).1, hrow _ (minus_bound ρ 0 f hf).1⟩

theorem sum_individual_rows {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℤ → ℂ)
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) :
    (∑' a : ℤ, plusCoefficients f (a, -1)) +
      (∑' a : ℤ, minusCoefficients f (a, -1)) = f (-1) := by
  have hp := individual_rows_summable hρ f hf
  rw [← hp.1.of_norm.tsum_add hp.2.of_norm]
  exact row_tsum f

/-- The source factors 2*pi, one half, and -epsilon/pi. -/
theorem source_normalization (ε : ℝ) (f : ℤ → ℂ) :
    (-ε / Real.pi : ℝ) • ((2 * Real.pi : ℝ) •
      (Complex.I / 2 * ∑' a : ℤ, row f a)) = -Complex.I * (ε : ℂ) * f (-1) := by
  rw [row_tsum]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ]


theorem normalized_row (ε : ℝ) (f : ℤ → ℂ) (a : ℤ) :
    (-ε / Real.pi : ℝ) • ((2 * Real.pi : ℝ) • (Complex.I / 2 * row f a)) =
      if a = 0 then -Complex.I * (ε : ℂ) * f (-1) else 0 := by
  rw [row_eq]
  split_ifs with ha
  · simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]
  · rw [mul_zero, smul_zero, smul_zero]

end EulerLean.Patch.RegularLogLinearCoefficient
