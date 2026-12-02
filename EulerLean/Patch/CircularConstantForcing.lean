import EulerLean.Patch.CircularMultiplier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual constant forcing cancellation for the circular multiplier

Source: PDF page83. The explicit solution is L^{-1}(exp(tL)-1)f,
not a time integral estimated by its elapsed length. Every higher-mode
coefficient solves its genuine differential equation with zero initial
value. Actual weighted summability precedes the uniform Wiener bounds;
the order1 and order2 norms together are bounded by8 times the forcing's
order1 norm, for every real core time.

This is a statement about the explicit source multiplier. Identification
with the actual contour linearization, time-dependent forcing removal
and nonlinear contour existence remain separate proof obligations.
-/

noncomputable section
namespace EulerLean.Patch.CircularConstantForcing

open CircularMultiplier
open scoped Topology

def solution (ε : ℝ) (f : ℤ → ℂ) (t : ℝ) : ℤ → ℂ :=
  inverse ε (fun m => evolution ε t f m - f m)

theorem initial (ε : ℝ) (f : ℤ → ℂ) : solution ε f 0 = 0 := by
  funext m
  simp only [solution, inverse, evolution, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, sub_self, zero_div, ite_self, Pi.zero_apply]

theorem coefficient_hasDerivAt {ε : ℝ} (hε : ε ^ 2 = 1) (f : ℤ → ℂ)
    (hlow : ∀ m : ℤ, |(m : ℝ)| < 2 → f m = 0) (t : ℝ) (m : ℤ) :
    HasDerivAt (fun s : ℝ => solution ε f s m)
      (diagonal ε (solution ε f t) m + f m) t := by
  by_cases hm : 2 ≤ |(m : ℝ)|
  · have hFreq := frequency_ne_zero hε hm
    have hExp : HasDerivAt
        (fun s : ℝ => Complex.exp ((s : ℂ) * frequency ε m))
        (Complex.exp ((t : ℂ) * frequency ε m) * frequency ε m) t := by
      simpa only [Complex.ofReal_one, one_mul] using!
        (((hasDerivAt_id t).ofReal_comp).mul_const (frequency ε m)).cexp
    have hD := ((hExp.mul_const (f m)).sub_const (f m)).div_const (frequency ε m)
    dsimp only [solution, inverse, evolution, diagonal]
    simp only [if_pos hm]
    convert! hD using 1
    field_simp [hFreq]
    ring
  · simpa only [solution, inverse, if_neg hm, diagonal, mul_zero,
      hlow m (lt_of_not_ge hm), add_zero] using
      (hasDerivAt_const t (0 : ℂ))

theorem evolution_sub_bound (ε t ρ : ℝ) (k : ℕ) (f : ℤ → ℂ)
    (hf : Summable (fun m : ℤ => weight ρ k m * ‖f m‖)) :
    Summable (fun m : ℤ => weight ρ k m * ‖evolution ε t f m - f m‖) ∧
      wienerNorm ρ k (fun m => evolution ε t f m - f m) ≤ 2 * wienerNorm ρ k f := by
  have hpoint (m : ℤ) :
      weight ρ k m * ‖evolution ε t f m - f m‖ ≤ 2 * (weight ρ k m * ‖f m‖) := by
    have hnorm : ‖evolution ε t f m - f m‖ ≤ 2 * ‖f m‖ := by
      simpa only [norm_evolution, two_mul] using norm_sub_le (evolution ε t f m) (f m)
    exact (mul_le_mul_of_nonneg_left hnorm (weight_pos ρ k m).le).trans_eq (by ring)
  have hs : Summable (fun m : ℤ => weight ρ k m * ‖evolution ε t f m - f m‖) :=
    (hf.mul_left 2).of_nonneg_of_le
      (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)) hpoint
  have hb := Summable.tsum_le_tsum hpoint hs (hf.mul_left 2)
  rw [tsum_mul_left] at hb
  exact ⟨hs, hb⟩

theorem uniform_bound {ε ρ : ℝ} (hε : ε ^ 2 = 1) (f : ℤ → ℂ)
    (hf : Summable (fun m : ℤ => weight ρ 1 m * ‖f m‖)) (t : ℝ) :
    Summable (fun m : ℤ => weight ρ 1 m * ‖solution ε f t m‖) ∧
      Summable (fun m : ℤ => weight ρ 2 m * ‖solution ε f t m‖) ∧
      wienerNorm ρ 1 (solution ε f t) + wienerNorm ρ 2 (solution ε f t) ≤
        8 * wienerNorm ρ 1 f := by
  obtain ⟨hDiff, hDiffBound⟩ := evolution_sub_bound ε t ρ 1 f hf
  obtain ⟨hOne, hTwo, hGain⟩ := inverse_gain hε (fun m => evolution ε t f m - f m) hDiff
  refine ⟨hOne, hTwo, hGain.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hDiffBound (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

end EulerLean.Patch.CircularConstantForcing
