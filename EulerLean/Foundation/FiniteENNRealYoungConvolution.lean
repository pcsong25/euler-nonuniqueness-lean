/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! Finite ENNReal Young inequality, with possibly infinite norms.
Pinned READ-ONLY source: PDE/Analysis/Integration/Convolution/Young.lean,
revision188c7213dc6d05ac2eb37bfaa612fac638d51d4e, full SHA256
 a2feb0240334430820ffa91b3c4f8a35264114d85f13ccacb949c7d22db24723.
Exact license: LICENSES/LeanPDE-Apache-2.0.txt.
Finite proof core reused from existing Scratch/ConvolutionYoungPortWIP.lean,
SHA256 e0db39f60e951e9c581ee1b862b6af5e251f363b97e840e231dfc60edcd66c55;
that historical WIP and the private originals remain unchanged.
Only the four finite-exponent ENNReal statements are retained. The WIP
already replaced seven CAS reciprocal identities by field_simp/ring and
removed three obsolete4.35 norm-rewrite measurability arguments.
This extraction changes namespace/visibility, trims unrelated tails/imports
and normalizes whitespace only. Positive real exponents, zero Holder
weights and infinite input norms remain genuine. No real Bochner/AE
integrability, infinite-exponent theorem or Euler/pressure estimate is here.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.FiniteENNRealYoungConvolution
open MeasureTheory ENNReal
open scoped ENNReal

/-- The nonnegative three-factor decomposition for Young's inequality, including zero weights. -/
private theorem young_factorization {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpr : p ≤ r) (hqr : q ≤ r) (a b : ℝ≥0∞) :
    (a ^ p * b ^ q) ^ (1 / r) *
      ((a ^ p) ^ (1 / p - 1 / r) * (b ^ q) ^ (1 / q - 1 / r)) = a * b := by
  have hr : 0 < r := by linarith
  have hpw : 0 ≤ 1 / p - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpr)
  have hqw : 0 ≤ 1 / q - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hq hqr)
  rw [mul_rpow_of_nonneg _ _ (by positivity)]
  simp only [← rpow_mul]
  calc
    _ = (a ^ (p * (1 / r)) * a ^ (p * (1 / p - 1 / r))) *
        (b ^ (q * (1 / r)) * b ^ (q * (1 / q - 1 / r))) := by ac_rfl
    _ = a ^ (p * (1 / r) + p * (1 / p - 1 / r)) *
        b ^ (q * (1 / r) + q * (1 / q - 1 / r)) := by
      rw [rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hp.le hpw),
        rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hq.le hqw)]
    _ = a * b := by
      have hp' : p * (1 / r) + p * (1 / p - 1 / r) = 1 := by field_simp [hp.ne', hq.ne', hr.ne']; ring
      have hq' : q * (1 / r) + q * (1 / q - 1 / r) = 1 := by field_simp [hp.ne', hq.ne', hr.ne']; ring
      rw [hp', hq', rpow_one, rpow_one]

/-- Three-factor Hölder in the form used for finite-exponent Young inequalities. -/
private theorem lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpr : p ≤ r) (hqr : q ≤ r) (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ r ≤ (∫⁻ x, f x ^ p * g x ^ q ∂μ) *
      ((∫⁻ x, f x ^ p ∂μ) ^ (r / p - 1) *
        (∫⁻ x, g x ^ q ∂μ) ^ (r / q - 1)) := by
  have hr : 0 < r := by linarith
  let F : Fin 3 → α → ℝ≥0∞ :=
    ![fun x ↦ f x ^ p * g x ^ q, fun x ↦ f x ^ p, fun x ↦ g x ^ q]
  let w : Fin 3 → ℝ := ![1 / r, 1 / p - 1 / r, 1 / q - 1 / r]
  have h := lintegral_prod_norm_pow_le Finset.univ
    (μ := μ) (f := F) (p := w)
    (by intro i _; fin_cases i <;> dsimp [F] <;> fun_prop)
    (by simp only [w, Fin.sum_univ_succ]; dsimp; linarith)
    (by
      intro i _
      fin_cases i
      · dsimp [w]; positivity
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le hp hpr)
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le hq hqr))
  simp only [Fin.prod_univ_succ, F, w, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one] at h
  simp_rw [young_factorization hp hq hpr hqr] at h
  have hpow := rpow_le_rpow h hr.le
  have hw₀ : (1 / r) * r = 1 := by field_simp [hp.ne', hq.ne', hr.ne']
  have hw₁ : (1 / p - 1 / r) * r = r / p - 1 := by field_simp [hp.ne', hq.ne', hr.ne']
  have hw₂ : (1 / q - 1 / r) * r = r / q - 1 := by field_simp [hp.ne', hq.ne', hr.ne']
  simpa only [mul_rpow_of_nonneg _ _ hr.le, ← rpow_mul, hw₀, hw₁, hw₂, rpow_one] using hpow

/-- Young's power-integral inequality for all finite positive admissible exponents. -/
private theorem lintegral_convolution_rpow_le {G : Type*} [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G)
    [SFinite μ] [Measure.IsAddLeftInvariant μ] [Measure.IsNegInvariant μ]
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpr : p ≤ r) (hqr : q ≤ r) (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (∫⁻ y, f (x - y) * g y ∂μ) ^ r ∂μ) ≤
      (∫⁻ x, f x ^ p ∂μ) ^ (r / p) * (∫⁻ x, g x ^ q ∂μ) ^ (r / q) := by
  have hr : 0 < r := by linarith
  let a := ∫⁻ x, f x ^ p ∂μ
  let b := ∫⁻ x, g x ^ q ∂μ
  let F : G → G → ℝ≥0∞ := fun x y ↦ f (x - y) ^ p * g y ^ q
  have hF : Measurable (Function.uncurry F) := by dsimp [F]; fun_prop
  have hpoint (x : G) : (∫⁻ y, f (x - y) * g y ∂μ) ^ r ≤
      (∫⁻ y, F x y ∂μ) * (a ^ (r / p - 1) * b ^ (r / q - 1)) := by
    simpa only [a, b, F, lintegral_sub_left_eq_self (fun z ↦ f z ^ p) x] using
      lintegral_mul_rpow_le (μ := μ) (f := fun y ↦ f (x - y)) hp hq hpr hqr hpqr
        (hf.comp (measurable_const.sub measurable_id)) hg
  have htotal : (∫⁻ x, ∫⁻ y, F x y ∂μ ∂μ) = a * b := by
    rw [lintegral_lintegral_swap hF.aemeasurable]
    have hinner (y : G) : (∫⁻ x, F x y ∂μ) = a * g y ^ q := by
      dsimp [F]
      rw [lintegral_mul_const _ (show Measurable (fun x : G ↦ f (x - y) ^ p)
        from (hf.comp (measurable_id.sub measurable_const)).pow_const _),
        lintegral_sub_right_eq_self (fun z ↦ f z ^ p) y]
    simp_rw [hinner]
    exact lintegral_const_mul _ (hg.pow_const _)
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, F x y ∂μ) * (a ^ (r / p - 1) * b ^ (r / q - 1)) ∂μ :=
      lintegral_mono hpoint
    _ = (a * b) * (a ^ (r / p - 1) * b ^ (r / q - 1)) := by
      rw [lintegral_mul_const _ hF.lintegral_prod_right, htotal]
    _ = (a * a ^ (r / p - 1)) * (b * b ^ (r / q - 1)) := by ac_rfl
    _ = a ^ (r / p) * b ^ (r / q) := by
      have ha : 0 ≤ r / p - 1 := sub_nonneg.mpr ((one_le_div hp).mpr hpr)
      have hb : 0 ≤ r / q - 1 := sub_nonneg.mpr ((one_le_div hq).mpr hqr)
      calc
        _ = (a ^ (1 : ℝ) * a ^ (r / p - 1)) *
            (b ^ (1 : ℝ) * b ^ (r / q - 1)) := by rw [rpow_one, rpow_one]
        _ = _ := by
          rw [← rpow_add_of_nonneg 1 _ zero_le_one ha,
            ← rpow_add_of_nonneg 1 _ zero_le_one hb]
          congr 2 <;> ring

/-- Young's inequality for finite positive exponents, without finite-norm assumptions. -/
theorem eLpNorm_lintegral_convolution_le {G : Type*} [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G)
    [SFinite μ] [Measure.IsAddLeftInvariant μ] [Measure.IsNegInvariant μ]
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpr : p ≤ r) (hqr : q ≤ r) (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (fun x ↦ ∫⁻ y, f (x - y) * g y ∂μ) (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have hr : 0 < r := by linarith
  have hkernel : Measurable (fun z : G × G ↦ f (z.1 - z.2) * g z.2) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ofReal_pos.mpr hr)) ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ofReal_pos.mpr hp)) ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ofReal_pos.mpr hq)) ofReal_ne_top]
  simp only [toReal_ofReal hp.le, toReal_ofReal hq.le, toReal_ofReal hr.le, enorm_eq_self]
  have h := rpow_le_rpow (lintegral_convolution_rpow_le μ hp hq hpr hqr hpqr hf hg)
    (by positivity : (0 : ℝ) ≤ 1 / r)
  have hpr' : r / p * (1 / r) = 1 / p := by field_simp [hp.ne', hq.ne', hr.ne']
  have hqr' : r / q * (1 / r) = 1 / q := by field_simp [hp.ne', hq.ne', hr.ne']
  simpa only [mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r),
    ← rpow_mul, hpr', hqr'] using h

end EulerLean.FiniteENNRealYoungConvolution
