/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Imported.LeanPDE.DoubleRieszCore
import EulerLean.Imported.LeanPDE.CoordinateDifferentialCore
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The pinned double-Riesz weak-Poisson pairing, with actual integrability

Adapted from read-only LeanPDE revision
`188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, original path
`PDE/Analysis/Fourier/DoubleRiesz.lean`, full original SHA256
`364efb947dc6720d0c0825703c7a0c17f063a5e511de41b4e275dc28ccf1d09a`.
The Apache-2.0 header is preserved; complete license:
`LICENSES/LeanPDE-Apache-2.0.txt`.

The original realTestL2, its representative theorem, real-inner-pairing
calculation and final weak-Poisson theorem types are retained. Module/public/
expose syntax and private notation imports are omitted. The coordinate
derivative expressions are the exact definitions in CoordinateDifferentialCore.

Compatibility adaptation: the original general weak-derivative-to-Fourier
bridge is replaced by PRIMARY mathlib `SchwartzMap.fourier_lineDerivOp_eq`
and `SchwartzMap.toLp_fourier_eq`, applied to the actual compact C∞ test.
Thus the concrete test Fourier identities are proved here, with no supplied
weak derivative or multiplier-identification hypothesis. The Fourier inner
calculation is retained with its proved concrete Fourier identity as input.
Actual integrability of both tested densities is also proved explicitly.

No realness, general-q Calderón–Zygmund estimate, physical-kernel identity,
pressure reconstruction or momentum equation is asserted by this module.
-/

noncomputable section

open FourierTransform MeasureTheory Set Complex PDE
open scoped ENNReal ComplexConjugate SchwartzMap LineDeriv

namespace PDE.Analysis.Fourier

local notation:max "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The complex L2 class of the actual real compactly supported function. -/
def realTestL2 {χ : ℝ^n → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    Lp ℂ 2 (volume : Measure (ℝ^n)) :=
  ((Complex.continuous_ofReal.comp hχ).memLp_of_hasCompactSupport
    (hc.comp_left Complex.ofReal_zero)).toLp (fun x ↦ (χ x : ℂ))

theorem coeFn_realTestL2 {χ : ℝ^n → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    (realTestL2 hχ hc : ℝ^n → ℂ) =ᵐ[volume] fun x ↦ (χ x : ℂ) :=
  MemLp.coeFn_toLp _

/-- Compact smooth tests are genuine Schwartz functions, without an
assumed weak-derivative certificate. -/
def realTestSchwartz {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    𝓢(ℝ^n, ℂ) :=
  (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ)

theorem realTestL2_eq_toLp_realTestSchwartz {χ : ℝ^n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    realTestL2 hχ.continuous hc = (realTestSchwartz hχ hc).toLp 2 := by
  apply Lp.ext
  exact (coeFn_realTestL2 hχ.continuous hc).trans
    ((realTestSchwartz hχ hc).coeFn_toLp 2).symm

/-- The Schwartz derivative is the actual complexified coordinate
derivative of the real test. -/
theorem lineDerivOp_realTestSchwartz {χ : ℝ^n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (i : Fin n) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (realTestSchwartz hχ hc) =
      realTestSchwartz (contDiff_top_partialDeriv (i := i) hχ) (hc.iteratedPartialDeriv [i]) := by
  ext x
  change fderiv ℝ (fun y ↦ (χ y : ℂ)) x (EuclideanSpace.single i (1 : ℝ)) =
    ((partialDeriv i χ x : ℝ) : ℂ)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x ((hχ.differentiable (by simp)) x).hasFDerivAt
  simpa only [partialDeriv, ContinuousLinearMap.comp_apply, Function.comp_def, Complex.ofRealCLM_apply]
    using congrArg (fun L : ℝ^n →L[ℝ] ℂ ↦ L (EuclideanSpace.single i (1 : ℝ))) hd.fderiv

/-- Actual L2 Fourier differentiation of the compact smooth test. -/
theorem fourier_realTestL2_partialDeriv_ae {χ : ℝ^n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (i : Fin n) :
    ((𝓕 (realTestL2 (contDiff_top_partialDeriv (i := i) hχ).continuous
      (hc.iteratedPartialDeriv [i])) : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I) * (ξ i : ℂ) *
        (𝓕 (realTestL2 hχ.continuous hc) : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ := by
  let f := realTestSchwartz hχ hc
  have heq : realTestL2 (contDiff_top_partialDeriv (i := i) hχ).continuous
      (hc.iteratedPartialDeriv [i]) = (∂_{EuclideanSpace.single i (1 : ℝ)} f).toLp 2 := by
    rw [lineDerivOp_realTestSchwartz]
    exact realTestL2_eq_toLp_realTestSchwartz _ _
  rw [heq, realTestL2_eq_toLp_realTestSchwartz hχ hc, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} f)).coeFn_toLp 2,
    (𝓕 f).coeFn_toLp 2] with ξ h1 h0
  rw [h1, h0, SchwartzMap.fourier_lineDerivOp_eq]
  have htemp : (fun z : ℝ^n ↦ inner ℝ z (EuclideanSpace.single i (1 : ℝ))).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp]
  simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    Complex.real_smul, smul_eq_mul]
  ring

/-- Iterating the proved first-derivative formula gives the actual second
test derivative Fourier multiplier, including at frequency zero. -/
theorem fourier_realTestL2_secondDeriv_ae {χ : ℝ^n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (i j : Fin n) :
    ((𝓕 (realTestL2 (contDiff_top_iteratedPartialDeriv hχ [i, j]).continuous
      (hc.iteratedPartialDeriv [i, j])) : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume]
      fun ξ ↦ -((4 * Real.pi ^ 2 * ξ i * ξ j : ℝ) : ℂ) *
        (𝓕 (realTestL2 hχ.continuous hc) : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ := by
  have hi := fourier_realTestL2_partialDeriv_ae (contDiff_top_partialDeriv (i := j) hχ)
    (hc.iteratedPartialDeriv [j]) i
  have hj := fourier_realTestL2_partialDeriv_ae hχ hc j
  filter_upwards [hi, hj] with ξ hi hj
  simp only [iteratedPartialDeriv] at hi hj ⊢
  rw [hi, hj]
  push_cast
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ i : ℂ) * (ξ j : ℂ) *
    (𝓕 (realTestL2 hχ.continuous hc) : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ) * Complex.I_sq

/-- The genuine sum of the second test classes has the Laplacian Fourier
multiplier; no supplied weak-derivative identity is needed. -/
theorem fourier_realTestL2_laplacian_sum_ae {χ : ℝ^n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ((𝓕 (∑ k : Fin n, realTestL2 (contDiff_top_iteratedPartialDeriv hχ [k, k]).continuous
      (hc.iteratedPartialDeriv [k, k])) : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume]
      fun ξ ↦ -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (𝓕 (realTestL2 hχ.continuous hc) : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ := by
  let d : Fin n → Lp ℂ 2 (volume : Measure (ℝ^n)) := fun k ↦
    realTestL2 (contDiff_top_iteratedPartialDeriv hχ [k, k]).continuous (hc.iteratedPartialDeriv [k, k])
  have hsum : (𝓕 (∑ k, d k) : Lp ℂ 2 (volume : Measure (ℝ^n))) = ∑ k, 𝓕 (d k) :=
    map_sum (Lp.fourierTransformₗᵢ (ℝ^n) ℂ) d Finset.univ
  change ((𝓕 (∑ k, d k) : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume] _
  rw [hsum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k ↦ (𝓕 (d k) :
      Lp ℂ 2 (volume : Measure (ℝ^n)))), ae_all_iff.2 (fun k ↦ fourier_realTestL2_secondDeriv_ae hχ hc k k)]
    with ξ hs hk
  rw [hs, Finset.sum_apply]
  simp only [d, hk]
  rw [← Finset.sum_mul]
  congr 1
  have hnorm : ‖ξ‖ ^ 2 = ∑ k : Fin n, ξ k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [hnorm]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_neg_distrib, pow_two, mul_assoc]

/-- The original Fourier-inner calculation, with the concrete second
Fourier identity in place of the private general Sobolev certificate. -/
theorem inner_doubleRiesz_eq_neg_of_fourier (i j : Fin n)
    (f g D e : Lp ℂ 2 (volume : Measure (ℝ^n)))
    (hD : ((𝓕 D : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume]
      fun ξ ↦ -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (𝓕 g : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ)
    (he : ((𝓕 e : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume]
      fun ξ ↦ -((4 * Real.pi ^ 2 * ξ i * ξ j : ℝ) : ℂ) *
        (𝓕 g : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ) :
    inner ℂ (doubleRiesz i j f) D = -inner ℂ f e := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq f e, L2.inner_def, L2.inner_def,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [fourier_doubleRiesz_ae i j f, hD, he] with ξ h1 h2 h3
  rw [h1, h2, h3]
  simp only [RCLike.inner_apply, map_mul, conj_doubleRieszSymbol]
  have hsym := doubleRieszSymbol_mul_norm_sq i j ξ
  push_cast at hsym ⊢
  linear_combination (-(4 : ℂ) * (Real.pi : ℂ) ^ 2 *
    conj ((𝓕 f : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ) *
    (𝓕 g : Lp ℂ 2 (volume : Measure (ℝ^n))) ξ) * hsym

/-- The real part of a genuine L2 pairing with an actual real representative. -/
private theorem re_inner_eq_integral (A R : Lp ℂ 2 (volume : Measure (ℝ^n))) {r : ℝ^n → ℝ}
    (hR : (R : ℝ^n → ℂ) =ᵐ[volume] fun x ↦ (r x : ℂ)) :
    (inner ℂ A R).re = ∫ x, (A x).re * r x := by
  have hre := integral_re (L2.integrable_inner (𝕜 := ℂ) A R)
  simp only [RCLike.re_to_complex] at hre
  rw [L2.inner_def, ← hre]
  apply integral_congr_ae
  filter_upwards [hR] with x hx
  simp only [RCLike.inner_apply, hx, Complex.mul_re, Complex.conj_re,
    Complex.ofReal_re, Complex.conj_im, Complex.ofReal_im]
  ring

/-- Actual L2 test derivatives give actual absolutely integrable pairings. -/
theorem integrable_re_mul_iteratedPartialDeriv (A : Lp ℂ 2 (volume : Measure (ℝ^n)))
    {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (α : List (Fin n)) :
    Integrable (fun x ↦ (A x).re * iteratedPartialDeriv α χ x) volume := by
  have htest : MemLp (iteratedPartialDeriv α χ) 2 volume :=
    (contDiff_top_iteratedPartialDeriv hχ α).continuous.memLp_of_hasCompactSupport
      (hc.iteratedPartialDeriv α)
  exact (Lp.memLp A).re.integrable_mul htest

theorem integrable_re_mul_laplacian (A : Lp ℂ 2 (volume : Measure (ℝ^n)))
    {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Integrable (fun x ↦ (A x).re * PDE.laplacian χ x) volume := by
  have hsum := integrable_finsetSum Finset.univ
    (fun k _ ↦ integrable_re_mul_iteratedPartialDeriv A hχ hc [k, k])
  simpa only [PDE.laplacian, iteratedPartialDeriv, Finset.mul_sum] using hsum

/-- Weak form of Δ(RiRjF)=-∂i∂jF against a genuine C∞ compact real test.
This retains the original theorem's type. The concrete derivative and
Fourier identities are all proved from the actual test. -/
theorem integral_re_doubleRiesz_mul_laplacian (i j : Fin n)
    (F : Lp ℂ 2 (volume : Measure (ℝ^n))) {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    ∫ x, (doubleRiesz i j F x).re * PDE.laplacian χ x =
      -∫ x, (F x).re * iteratedPartialDeriv [i, j] χ x := by
  set G := realTestL2 hχ.continuous hc
  set d : Fin n → Lp ℂ 2 (volume : Measure (ℝ^n)) := fun k ↦
    realTestL2 (contDiff_top_iteratedPartialDeriv hχ [k, k]).continuous
      (hc.iteratedPartialDeriv [k, k])
  set e := realTestL2 (contDiff_top_iteratedPartialDeriv hχ [i, j]).continuous
      (hc.iteratedPartialDeriv [i, j])
  have hD := fourier_realTestL2_laplacian_sum_ae hχ hc
  have key := inner_doubleRiesz_eq_neg_of_fourier i j F G (∑ k, d k) e hD
    (fourier_realTestL2_secondDeriv_ae hχ hc i j)
  have hsum : ((∑ k, d k : Lp ℂ 2 (volume : Measure (ℝ^n))) : ℝ^n → ℂ) =ᵐ[volume]
      fun x ↦ ((PDE.laplacian χ x : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ d,
      ae_all_iff.2 fun k ↦ coeFn_realTestL2 (contDiff_top_iteratedPartialDeriv hχ [k, k]).continuous
        (hc.iteratedPartialDeriv [k, k])] with x hx hk
    rw [hx, Finset.sum_apply, PDE.laplacian, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hk k
  rw [← re_inner_eq_integral _ _ hsum, key, Complex.neg_re,
    re_inner_eq_integral _ _ (coeFn_realTestL2 _ _)]

/-- Both tested densities are genuinely integrable before the original
weak-Poisson identity is read as a distributional equation. -/
theorem integrable_and_integral_re_doubleRiesz_mul_laplacian (i j : Fin n)
    (F : Lp ℂ 2 (volume : Measure (ℝ^n))) {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    Integrable (fun x ↦ (doubleRiesz i j F x).re * PDE.laplacian χ x) volume ∧
      Integrable (fun x ↦ (F x).re * iteratedPartialDeriv [i, j] χ x) volume ∧
      (∫ x, (doubleRiesz i j F x).re * PDE.laplacian χ x) =
        -∫ x, (F x).re * iteratedPartialDeriv [i, j] χ x :=
  ⟨integrable_re_mul_laplacian _ hχ hc, integrable_re_mul_iteratedPartialDeriv _ hχ hc _,
    integral_re_doubleRiesz_mul_laplacian i j F hχ hc⟩

end PDE.Analysis.Fourier
