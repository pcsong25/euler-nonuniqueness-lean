/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Imported.LeanPDE.L2MultiplierCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The pinned double-Riesz L2 core

Adapted from the read-only LeanPDE revision
`188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, original path
`PDE/Analysis/Fourier/DoubleRiesz.lean`, full original SHA256
`364efb947dc6720d0c0825703c7a0c17f063a5e511de41b4e275dc28ccf1d09a`.
The Apache-2.0 copyright header is preserved; the license is reproduced at
`LICENSES/LeanPDE-Apache-2.0.txt`.

This retains the actual symbol, its elementary properties and L-infinity class,
the constructed L2 operator, its contraction bound, and its a.e. Fourier
identity. The private multiplier import is replaced by the faithful local
`L2MultiplierCore` port; all remaining imports are mathlib-only. Module/public/
expose syntax is removed. The private `ℝ^n` notation is reproduced locally as
`EuclideanSpace ℝ (Fin n)`, without importing CAS or the private Sobolev graph.
The theorem types are unchanged. The only retained-proof adaptation removes
the redundant measurability proof branch after `eLpNorm_exponent_top`: the
locked mathlib version states that identity without a measurability premise.
All other retained mathematical blocks are unchanged.

All later original blocks are omitted: weak-Poisson identities, realness of
operator outputs, weighted Sobolev preservation, and real test-function lemmas.
In particular this module does not yet identify the operator with a physical
kernel, velocity gradient, or pressure, and proves no general real-q estimate.
-/

noncomputable section

open FourierTransform MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate

namespace PDE.Analysis.Fourier

local notation:max "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The symbol `-ξᵢ ξⱼ / ‖ξ‖²` of the double Riesz transform `RᵢRⱼ`; it vanishes at the
origin. -/
def doubleRieszSymbol (i j : Fin n) (ξ : ℝ^n) : ℂ :=
  ((-(ξ i * ξ j) / ‖ξ‖ ^ 2 : ℝ) : ℂ)

private theorem abs_mul_apply_le_norm_sq (ξ : ℝ^n) (i j : Fin n) : |ξ i * ξ j| ≤ ‖ξ‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j) (abs_nonneg _)
    (norm_nonneg _)

/-- The double Riesz symbol is bounded by one. -/
theorem norm_doubleRieszSymbol_le (i j : Fin n) (ξ : ℝ^n) : ‖doubleRieszSymbol i j ξ‖ ≤ 1 := by
  rw [doubleRieszSymbol, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg]
  rcases eq_or_lt_of_le (sq_nonneg ‖ξ‖) with h | h
  · rw [← h, abs_zero, div_zero]
    exact zero_le_one
  · rw [abs_of_pos h, div_le_one h]
    exact abs_mul_apply_le_norm_sq ξ i j

/-- Multiplying the symbol by `‖ξ‖²` gives the polynomial `-ξᵢ ξⱼ`, also at the origin. -/
theorem doubleRieszSymbol_mul_norm_sq (i j : Fin n) (ξ : ℝ^n) :
    doubleRieszSymbol i j ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((-(ξ i * ξ j) : ℝ) : ℂ) := by
  rw [doubleRieszSymbol, ← Complex.ofReal_mul]
  congr 1
  rcases eq_or_lt_of_le (sq_nonneg ‖ξ‖) with h | h
  · have hξ : ξ = 0 := by
      have : ‖ξ‖ = 0 := by nlinarith [norm_nonneg ξ]
      exact norm_eq_zero.mp this
    simp [hξ]
  · exact div_mul_cancel₀ _ h.ne'

/-- The double Riesz symbol is measurable. -/
theorem measurable_doubleRieszSymbol (i j : Fin n) :
    Measurable (doubleRieszSymbol (n := n) i j) := by
  unfold doubleRieszSymbol
  fun_prop

/-- The double Riesz symbol is even. -/
theorem doubleRieszSymbol_neg (i j : Fin n) (ξ : ℝ^n) :
    doubleRieszSymbol i j (-ξ) = doubleRieszSymbol i j ξ := by
  simp [doubleRieszSymbol]

/-- The double Riesz symbol is real. -/
theorem conj_doubleRieszSymbol (i j : Fin n) (ξ : ℝ^n) :
    conj (doubleRieszSymbol i j ξ) = doubleRieszSymbol i j ξ :=
  Complex.conj_ofReal _

/-- The double Riesz symbol is essentially bounded. -/
theorem memLp_top_doubleRieszSymbol (i j : Fin n) :
    MemLp (doubleRieszSymbol (n := n) i j) ∞ volume :=
  memLp_top_of_bound (measurable_doubleRieszSymbol i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_doubleRieszSymbol_le i j))

/-- The double Riesz symbol as an `L∞` class. -/
def doubleRieszSymbolLinf (i j : Fin n) : Lp ℂ ∞ (volume : Measure (ℝ^n)) :=
  (memLp_top_doubleRieszSymbol i j).toLp _

/-- The `L∞` class of the double Riesz symbol has norm at most one. -/
theorem norm_doubleRieszSymbolLinf_le (i j : Fin n) :
    ‖doubleRieszSymbolLinf (n := n) i j‖ ≤ 1 := by
  rw [doubleRieszSymbolLinf, Lp.norm_toLp, eLpNorm_exponent_top]
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure (ℝ^n)))
        (Filter.Eventually.of_forall (norm_doubleRieszSymbol_le (n := n) i j)))

/-- The double Riesz transform `RᵢRⱼ` on complex `L²(ℝⁿ)`. -/
def doubleRiesz (i j : Fin n) :
    Lp ℂ 2 (volume : Measure (ℝ^n)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ^n)) :=
  fourierMultiplierL2 (doubleRieszSymbolLinf i j)

/-- The double Riesz transform is a contraction of `L²`. -/
theorem norm_doubleRiesz_apply_le (i j : Fin n) (f : Lp ℂ 2 (volume : Measure (ℝ^n))) :
    ‖doubleRiesz i j f‖ ≤ ‖f‖ :=
  (norm_fourierMultiplierL2_apply_le _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_doubleRieszSymbolLinf_le i j))

/-- The Fourier transform of `RᵢRⱼ f` is the symbol times the Fourier transform of `f`. -/
theorem fourier_doubleRiesz_ae (i j : Fin n) (f : Lp ℂ 2 (volume : Measure (ℝ^n))) :
    ((𝓕 (doubleRiesz i j f) : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume]
      fun ξ ↦ doubleRieszSymbol i j ξ * (𝓕 f : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ := by
  rw [doubleRiesz, fourierMultiplierL2_apply, fourier_fourierInv_eq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (doubleRieszSymbolLinf (n := n) i j) (𝓕 f),
    (memLp_top_doubleRieszSymbol (n := n) i j).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', smul_eq_mul, doubleRieszSymbolLinf, h2]

end PDE.Analysis.Fourier
