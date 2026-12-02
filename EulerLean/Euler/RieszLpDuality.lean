/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Euler.RealRieszSymmetry
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import EulerLean.Euler.TimeConvolutionFubini

/-!
# Actual signed-power dual membership and real Riesz duality

The truncated signed-power proof pattern is adapted from the READ-ONLY
LeanPDE revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, original path
`PDE/Analysis/MeasureTheory/Lp/Duality.lean`, theorem
`MeasureTheory.Lp.eLpNorm_le_opNorm_of_indicator_eq` (lines126--243),
full source SHA256
`30b138235617d73f6a93363218bc8466a176e943d15be50be6c1df44676a5586`.
The Apache license is reproduced in `LICENSES/LeanPDE-Apache-2.0.txt`.
No private module or broad dual-functional/Radon-Nikodym graph is imported.

Both SPATIAL and AMPLITUDE truncations are finite before the signed power
is tested. Its actual L2 and Lp membership and genuine product integrability
are proved before testing. The conjugate power is NOT assumed integrable:
its true norm bound follows from monotone convergence. The zero integral
case is handled before positive real powers are canceled.

This gives a proved generic strong-p to conjugate-q transfer for an actual
self-adjoint real L2 CLM, from its actual strong-p bound. Real Riesz symmetry
supplies the true self-adjointness. Actual physical T columns and their
real/imaginary parts give the scalar Riesz bound with factor `(2*pi)^(-1)`;
all a.e. representative transfer and finite seminorm guards are explicit.

The transfer theorems are ANALYTIC IMPLICATIONS with an explicit strong-p
premise. The actual interpolation theorem must discharge that premise in a
subsequent Riesz bound. This module alone claims no general-q physical
canonical-gradient estimate, source Lemma6.2 or L3 pressure theorem.
-/

noncomputable section
namespace EulerLean.Euler.RieszLpDuality
open Set Filter Function MeasureTheory
open scoped ENNReal Topology

theorem memLp_of_pairing_bound {p q C : ℝ} (hpq : p.HolderConjugate q) (hC : 0 ≤ C)
    {g : Plane → ℝ} (hgm : Measurable g) (hg2 : MemLp g 2 volume)
    (hpair : ∀ φ : Plane → ℝ, MemLp φ 2 volume → MemLp φ (ENNReal.ofReal p) volume →
      |∫ x : Plane, g x * φ x| ≤ C * (eLpNorm φ (ENNReal.ofReal p) volume).toReal) :
    MemLp g (ENNReal.ofReal q) volume ∧ (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤ C := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let A : ℕ → Set Plane := fun n => Metric.closedBall 0 (n : ℝ) ∩ {x | ‖g x‖ ≤ (n : ℝ)}
  let v : ℕ → Plane → ℝ := fun n => (A n).indicator (fun x => ‖g x‖ ^ q)
  let φ : ℕ → Plane → ℝ := fun n => (A n).indicator (fun x =>
    if 0 ≤ g x then ‖g x‖ ^ (q - 1) else -(‖g x‖ ^ (q - 1)))
  have hA (n : ℕ) : MeasurableSet (A n) := Metric.isClosed_closedBall.measurableSet.inter
    (measurableSet_le hgm.norm measurable_const)
  have hAf (n : ℕ) : (volume : Measure Plane) (A n) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) measure_closedBall_lt_top).ne
  have hvm (n : ℕ) : Measurable (v n) := (hgm.norm.pow_const _).indicator (hA n)
  have hφm (n : ℕ) : Measurable (φ n) :=
    (Measurable.ite (measurableSet_le measurable_const hgm)
      (hgm.norm.pow_const (q - 1)) (hgm.norm.pow_const (q - 1)).neg).indicator (hA n)
  have hvnonneg (n : ℕ) (x : Plane) : 0 ≤ v n x :=
    indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg (g y)) _) x
  have hφnorm (n : ℕ) (x : Plane) :
      ‖φ n x‖ = (A n).indicator (fun x => ‖g x‖ ^ (q - 1)) x := by
    simp only [φ, norm_indicator_eq_indicator_norm, apply_ite, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ite_self]
  have hφLp (n : ℕ) (r : ℝ≥0∞) : MemLp (φ n) r volume := by
    have hb := memLp_indicator_const r (hA n) ((n : ℝ) ^ (q - 1)) (Or.inr (hAf n))
    apply hb.mono' (hφm n).aestronglyMeasurable
    filter_upwards [] with x
    rw [hφnorm]
    by_cases hx : x ∈ A n
    · simp only [indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) hx.2 hpq.symm.sub_one_pos.le
    · simp only [indicator_of_notMem hx, le_refl]
  have hvint (n : ℕ) : Integrable (v n) volume := by
    have hb := memLp_indicator_const 1 (hA n) ((n : ℝ) ^ q) (Or.inr (hAf n))
    apply memLp_one_iff_integrable.mp
    apply hb.mono' (hvm n).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (hvnonneg n x)]
    by_cases hx : x ∈ A n
    · simp only [v, indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) hx.2 hpq.symm.pos.le
    · simp only [v, indicator_of_notMem hx, le_refl]
  have hφpow (n : ℕ) (x : Plane) : ‖φ n x‖ ^ p = v n x := by
    rw [hφnorm]
    by_cases hx : x ∈ A n
    · simp only [v, indicator_of_mem hx]
      rw [← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj]
    · simp only [v, indicator_of_notMem hx, Real.zero_rpow hpq.ne_zero]
  have hφprod (n : ℕ) (x : Plane) : φ n x * g x = v n x := by
    have hpower : ‖g x‖ ^ (q - 1) * ‖g x‖ = ‖g x‖ ^ q := by
      simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add_of_nonneg
        (norm_nonneg (g x)) hpq.symm.sub_one_pos.le zero_le_one).symm
    by_cases hx : x ∈ A n
    · simp only [φ, v, indicator_of_mem hx]
      split_ifs with hsign
      · simpa only [Real.norm_eq_abs, abs_of_nonneg hsign] using hpower
      · simpa only [Real.norm_eq_abs, abs_of_nonpos (le_of_lt (lt_of_not_ge hsign)),
          neg_mul, mul_neg] using hpower
    · simp only [φ, v, indicator_of_notMem hx, zero_mul]
  have hYnonneg (n : ℕ) : 0 ≤ ∫ x : Plane, v n x := integral_nonneg (hvnonneg n)
  have hnorm (n : ℕ) :
      (eLpNorm (φ n) (ENNReal.ofReal p) volume).toReal = (∫ x : Plane, v n x) ^ p⁻¹ := by
    rw [(hφLp n (ENNReal.ofReal p)).eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.pos.le,
      integral_congr_ae (Eventually.of_forall (hφpow n)),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (hYnonneg n) _)]
  have hYbound (n : ℕ) : ∫ x : Plane, v n x ≤ C ^ q := by
    have htested : Integrable (fun x : Plane => g x * φ n x) volume :=
      hg2.integrable_mul (hφLp n 2)
    have hEq : (∫ x : Plane, g x * φ n x) = ∫ x : Plane, v n x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (mul_comm _ _).trans (hφprod n x)
    have hY : ∫ x : Plane, v n x ≤ C * (∫ x : Plane, v n x) ^ p⁻¹ := by
      simpa only [hEq, abs_of_nonneg (hYnonneg n), hnorm] using hpair (φ n) (hφLp n 2) (hφLp n (ENNReal.ofReal p))
    have hroot : (∫ x : Plane, v n x) ^ q⁻¹ ≤ C := by
      rcases (hYnonneg n).eq_or_lt with hz | hpos
      · rw [← hz, Real.zero_rpow (inv_ne_zero hpq.symm.ne_zero)]
        exact hC
      · refine (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos p⁻¹)).mp ?_
        simpa only [← Real.rpow_add hpos, hpq.symm.inv_add_inv_eq_one, Real.rpow_one] using hY
    calc
      ∫ x : Plane, v n x = ((∫ x : Plane, v n x) ^ q⁻¹) ^ q :=
        (Real.rpow_inv_rpow (hYnonneg n) hpq.symm.ne_zero).symm
      _ ≤ C ^ q := Real.rpow_le_rpow (Real.rpow_nonneg (hYnonneg n) _) hroot hpq.symm.pos.le
  have hmono (x : Plane) : Monotone (fun n => ENNReal.ofReal (v n x)) := by
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    apply indicator_le_indicator_apply_of_subset
    · intro y hy
      exact ⟨Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hnm) hy.1,
        (show ‖g y‖ ≤ (n : ℝ) from hy.2).trans (Nat.cast_le.mpr hnm)⟩
    · exact Real.rpow_nonneg (norm_nonneg _) _
  have hlim (x : Plane) : Tendsto (fun n => ENNReal.ofReal (v n x)) atTop
      (𝓝 (ENNReal.ofReal (‖g x‖ ^ q))) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ ‖g x‖)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
    have hxA : x ∈ A n := ⟨by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (le_max_left ‖x‖ ‖g x‖).trans (hN.trans (Nat.cast_le.mpr hn)),
      (le_max_right ‖x‖ ‖g x‖).trans (hN.trans (Nat.cast_le.mpr hn))⟩
    simp only [v, indicator_of_mem hxA]
  have hpower : (∫⁻ x : Plane, ENNReal.ofReal (‖g x‖ ^ q)) ≤ ENNReal.ofReal (C ^ q) :=
    le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hvm n).ennreal_ofReal.aemeasurable)
      (Eventually.of_forall hmono) (Eventually.of_forall hlim)) fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hvint n) (Eventually.of_forall (hvnonneg n))]
      exact ENNReal.ofReal_le_ofReal (hYbound n)
  have hnormBound : eLpNorm g (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.symm.pos.le]
    have he : (∫⁻ x : Plane, ‖g x‖ₑ ^ q) = ∫⁻ x : Plane, ENNReal.ofReal (‖g x‖ ^ q) := by
      simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le, ofReal_norm]
    rw [he]
    calc
      _ ≤ ENNReal.ofReal (C ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hpower (by positivity)
      _ = ENNReal.ofReal C := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC _) (by positivity),
          one_div, Real.rpow_rpow_inv hC hpq.symm.ne_zero]
  have hgq : MemLp g (ENNReal.ofReal q) volume :=
    ⟨hgm.aestronglyMeasurable, hnormBound.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hgq, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnormBound).trans_eq (ENNReal.toReal_ofReal hC)⟩

open RieszGradientL2
open scoped InnerProductSpace

theorem selfAdjoint_transfer {p q C : ℝ} (hpq : p.HolderConjugate q) (hC : 0 ≤ C)
    (T : RealL2 →L[ℝ] RealL2)
    (hsym : ∀ f g : RealL2, inner ℝ (T f) g = inner ℝ f (T g))
    (hstrong : ∀ g : RealL2, MemLp (g : Plane → ℝ) (ENNReal.ofReal p) volume →
      MemLp (T g : Plane → ℝ) (ENNReal.ofReal p) volume ∧
        (eLpNorm (T g : Plane → ℝ) (ENNReal.ofReal p) volume).toReal ≤
          C * (eLpNorm (g : Plane → ℝ) (ENNReal.ofReal p) volume).toReal)
    {f : Plane → ℝ} (hf2 : MemLp f 2 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (T (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume ∧
      (eLpNorm (T (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume).toReal ≤
        C * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 := hpq.symm.ennrealOfReal
  apply memLp_of_pairing_bound hpq (mul_nonneg hC ENNReal.toReal_nonneg)
    (Lp.stronglyMeasurable (T (hf2.toLp f))).measurable (Lp.memLp _)
  intro φ hφ2 hφp
  let F : RealL2 := hf2.toLp f
  let Φ : RealL2 := hφ2.toLp φ
  have hΦp : MemLp (Φ : Plane → ℝ) (ENNReal.ofReal p) volume := MemLp.ae_eq hφ2.coeFn_toLp.symm hφp
  have hTΦ := hstrong Φ hΦp
  have hnormΦ : eLpNorm (Φ : Plane → ℝ) (ENNReal.ofReal p) volume =
      eLpNorm φ (ENNReal.ofReal p) volume := eLpNorm_congr_ae hφ2.coeFn_toLp
  have hiL : Integrable (fun x : Plane => T F x * φ x) volume := (Lp.memLp (T F)).integrable_mul hφ2
  have hiR : Integrable (fun x : Plane => f x * T Φ x) volume := hf2.integrable_mul (Lp.memLp (T Φ))
  have he : (∫ x : Plane, T F x * φ x) = ∫ x : Plane, f x * T Φ x := by
    calc
      _ = inner ℝ (T F) Φ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hφ2.coeFn_toLp] with x hx
        simp only [RCLike.inner_apply, F, Φ, hx, conj_trivial, mul_comm]
      _ = inner ℝ F (T Φ) := hsym F Φ
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with x hx
        simp only [RCLike.inner_apply, F, Φ, hx, conj_trivial, mul_comm]
  have hHolder := TimeConvolutionFubini.integral_norm_smul_le hTΦ.1 hfq
  change |∫ x : Plane, T F x * φ x| ≤ _
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x : Plane, ‖f x * T Φ x‖ := norm_integral_le_integral_norm _
    _ ≤ (eLpNorm f (ENNReal.ofReal q) volume).toReal *
        (eLpNorm (T Φ : Plane → ℝ) (ENNReal.ofReal p) volume).toReal := by
      simpa only [smul_eq_mul] using hHolder.2
    _ ≤ (eLpNorm f (ENNReal.ofReal q) volume).toReal *
        (C * (eLpNorm φ (ENNReal.ofReal p) volume).toReal) := by
      rw [hnormΦ] at hTΦ
      exact mul_le_mul_of_nonneg_left hTΦ.2 ENNReal.toReal_nonneg
    _ = _ := by ring

theorem norm_basis (i : Fin 2) : ‖SmoothCanonicalRieszL2.basis i‖ = 1 := by
  fin_cases i <;> simp [SmoothCanonicalRieszL2.basis]

theorem pointwise_riesz_bound (i j : Fin 2) (f : RealL2) :
    ∀ᵐ x ∂volume, ‖riesz i j f x‖ ≤ (2 * Real.pi)⁻¹ * ‖operator f x‖ := by
  have hπ : 0 < 2 * Real.pi := by positivity
  filter_upwards [coeFn_operator f] with x hx
  have heval : ‖operator f x (SmoothCanonicalRieszL2.basis i)‖ ≤ ‖operator f x‖ := by
    simpa only [norm_basis, mul_one] using (operator f x).le_opNorm (SmoothCanonicalRieszL2.basis i)
  have hb : (2 * Real.pi) * ‖riesz i j f x‖ ≤ ‖operator f x‖ := by
    fin_cases j
    · change (2 * Real.pi) * ‖riesz i 0 f x‖ ≤ ‖operator f x‖
      have he := pointwise_im f x i
      rw [← hx] at he
      calc
        _ = |-(2 * Real.pi) * riesz i 0 f x| := by
          rw [abs_mul, abs_neg, abs_of_pos hπ, Real.norm_eq_abs]
        _ = |(operator f x (SmoothCanonicalRieszL2.basis i)).im| := congrArg abs he.symm
        _ ≤ _ := (Complex.abs_im_le_norm _).trans heval
    · change (2 * Real.pi) * ‖riesz i 1 f x‖ ≤ ‖operator f x‖
      have he := pointwise_re f x i
      rw [← hx] at he
      calc
        _ = |(2 * Real.pi) * riesz i 1 f x| := by rw [abs_mul, abs_of_pos hπ, Real.norm_eq_abs]
        _ = |(operator f x (SmoothCanonicalRieszL2.basis i)).re| := congrArg abs he.symm
        _ ≤ _ := (Complex.abs_re_le_norm _).trans heval
  have hb' : ‖riesz i j f x‖ ≤ ‖operator f x‖ / (2 * Real.pi) :=
    (le_div_iff₀ hπ).mpr (by simpa only [mul_comm] using hb)
  simpa only [div_eq_mul_inv, mul_comm] using hb'

theorem memLp_and_norm_riesz_of_operator (i j : Fin 2) (f : RealL2) {r : ℝ≥0∞}
    (hT : MemLp (operator f : Plane → Plane →L[ℝ] Plane) r volume) :
    MemLp (riesz i j f : Plane → ℝ) r volume ∧
      (eLpNorm (riesz i j f : Plane → ℝ) r volume).toReal ≤
        (2 * Real.pi)⁻¹ * (eLpNorm (operator f : Plane → Plane →L[ℝ] Plane) r volume).toReal := by
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hd : MemLp (fun x : Plane => (2 * Real.pi)⁻¹ * ‖operator f x‖) r volume :=
    hT.norm.const_mul _
  have hR : MemLp (riesz i j f : Plane → ℝ) r volume :=
    hd.mono' (Lp.aestronglyMeasurable _) (pointwise_riesz_bound i j f)
  have he := eLpNorm_mono_ae_real (p := r) (pointwise_riesz_bound i j f)
  have hscale : eLpNorm (fun x : Plane => (2 * Real.pi)⁻¹ * ‖operator f x‖) r volume =
      ‖(2 * Real.pi)⁻¹‖ₑ * eLpNorm (operator f : Plane → Plane →L[ℝ] Plane) r volume := by
    change eLpNorm ((2 * Real.pi)⁻¹ • (fun x : Plane => ‖operator f x‖)) r volume = _
    rw [eLpNorm_const_smul, eLpNorm_norm]
  rw [hscale] at he
  refine ⟨hR, ?_⟩
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hT.eLpNorm_ne_top) he
  simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hc] using hr

theorem riesz_transfer {p q C : ℝ} (hpq : p.HolderConjugate q) (hC : 0 ≤ C)
    (hstrong : ∀ g : RealL2, MemLp (g : Plane → ℝ) (ENNReal.ofReal p) volume →
      MemLp (operator g : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume ∧
        (eLpNorm (operator g : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume).toReal ≤
          C * (eLpNorm (g : Plane → ℝ) (ENNReal.ofReal p) volume).toReal)
    (i j : Fin 2) {f : Plane → ℝ} (hf2 : MemLp f 2 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (riesz i j (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume ∧
      (eLpNorm (riesz i j (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume).toReal ≤
        (C / (2 * Real.pi)) * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  apply selfAdjoint_transfer hpq (div_nonneg hC (by positivity)) (riesz i j)
    (RealRieszSymmetry.riesz_inner_symm i j) ?_ hf2 hfq
  intro g hgp
  have hT := hstrong g hgp
  have hR := memLp_and_norm_riesz_of_operator i j g hT.1
  refine ⟨hR.1, ?_⟩
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (eLpNorm (operator g : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume).toReal := hR.2
    _ ≤ (2 * Real.pi)⁻¹ * (C * (eLpNorm (g : Plane → ℝ) (ENNReal.ofReal p) volume).toReal) :=
      mul_le_mul_of_nonneg_left hT.2 (by positivity)
    _ = _ := by ring

end EulerLean.Euler.RieszLpDuality
