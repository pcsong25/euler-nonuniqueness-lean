/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.PlaneMaximalWeak
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Genuine strong-Lp plane-ball maximal estimates for every real p>1

This supplies the Hardy--Littlewood strong estimate used in source PDF p.66.
It applies to the actual centered supremum over ALL positive real radii,
including arbitrary AE-measurable representatives and data not globally in L1.
The operator norm factor is the genuine positive finite number
`2 * (16*p/(p-1))^(1/p)`, depending only on p.

Actual layer cake and the truncated weak16 bound first prove the power estimate
for finite-L1 data. Increasing bounded compact truncations and monotone
convergence then give the RAW ENNReal estimate without an L1 premise. Actual
finite input power integral proves finite output power integral and finite
maximal values a.e. BEFORE any output toReal is used. Every ball norm density
is genuinely integrable, and one conull set bounds its ordinary real average
for EVERY positive radius. No compact support or L-infinity hypothesis is used.
No Sobolev pointwise inequality, logarithmic flow estimate, Sobolev flow
existence or across-cutoff inverse-flow convergence is asserted.

The layer-cake and truncation proofs are adapted from the READ-ONLY private
LeanPDE revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`:
* `PDE/Analysis/MeasureTheory/Integral/Layercake.lean`, original SHA256
  `e575c8ee69327e4e494acb59584faea249d6776c5118fcf943f1f593a7dec170`;
* `PDE/Analysis/MeasureTheory/Maximal/Interval/Strong.lean`, original SHA256
  `4aeb3b98ac025afa7e5b499155269ecca3179d1e1b34908bc549c2187961d9c5`.
Both live originals were checked byte-exact against git-show at that pin.
The Apache header is retained; full license is in
`LICENSES/LeanPDE-Apache-2.0.txt`. The 1D interval proof is adapted to genuine
plane balls and weak constant16 instead of4. The bounded-truncation volume
uses actual finite ball volume. Module/public syntax and the final set-equality
proof are adapted to locked4.33; all unused private tactic imports are omitted.
The AE-representative, finite-Lp, real norm and actual-average wrappers are new.
Only primary mathlib and the audited actual plane weak bound are imported.
-/

noncomputable section
namespace EulerLean.PlaneMaximal
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

/-- Power layer cake for an almost everywhere finite ENNReal function. -/
theorem lintegral_rpow_eq_lintegral_superlevel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ᵐ x ∂μ, f x < ⊤)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, f x ^ p ∂μ) = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      μ {x | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  have hlayer := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (f := fun x ↦ (f x).toReal) (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aemeasurable hp
  have hleft : (∫⁻ x, f x ^ p ∂μ) = ∫⁻ x, ENNReal.ofReal ((f x).toReal ^ p) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hfin] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hx.ne]
  rw [hleft, hlayer]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  congr 1
  apply measure_congr
  filter_upwards [hfin] with x hx
  apply propext
  change t < (f x).toReal ↔ ENNReal.ofReal t < f x
  exact (ENNReal.ofReal_lt_iff_lt_toReal ht.le hx.ne).symm

/-- Power layer cake under the measure with density f gives the integral of its truncated tails. -/
theorem lintegral_rpow_eq_lintegral_truncated {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ᵐ x ∂μ, f x < ⊤)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, f x ^ p ∂μ) = ENNReal.ofReal (p - 1) * ∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | ENNReal.ofReal t < f x}, f x ∂μ) *
        ENNReal.ofReal (t ^ (p - 2)) := by
  have hfin' : ∀ᵐ x ∂μ.withDensity f, f x < ⊤ :=
    (withDensity_absolutelyContinuous μ f).ae_le hfin
  have hlayer := lintegral_rpow_eq_lintegral_superlevel (μ.withDensity f) hf hfin'
    (sub_pos.mpr hp)
  rw [lintegral_withDensity_eq_lintegral_mul μ hf (hf.pow_const (p - 1))] at hlayer
  have hpow (x : α) : f x * f x ^ (p - 1) = f x ^ p := by
    calc
      _ = f x ^ (1 : ℝ) * f x ^ (p - 1) := by rw [ENNReal.rpow_one]
      _ = f x ^ (1 + (p - 1)) :=
        (ENNReal.rpow_add_of_nonneg 1 (p - 1) (by norm_num) (sub_nonneg.mpr hp.le)).symm
      _ = _ := by congr 1; ring
  simp_rw [Pi.mul_apply, hpow,
    withDensity_apply f (measurableSet_lt measurable_const hf)] at hlayer
  have heq : p - 1 - 1 = p - 2 := by ring
  simpa only [heq] using hlayer


/-- The strong maximal bound for integrable data, obtained from truncated weak bounds and layer
cake. -/
theorem lintegral_maximal_rpow_le_of_lintegral_lt_top {ι : Type*}
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ y, f y) < ⊤) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, maximal r f x ^ p) ≤
      (2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1)) *
        ∫⁻ x, f x ^ p := by
  have hp₀ : 0 < p := lt_trans zero_lt_one hp
  have hfp : ∀ᵐ x, f x < ⊤ := ae_lt_top hf hfin.ne
  have hMm := (lowerSemicontinuous_maximal r hr hf).measurable
  have hMf := ae_maximal_lt_top r hr hfin
  have hMhalf : ∀ᵐ x, maximal r f x / 2 < ⊤ := by
    filter_upwards [hMf] with x hx
    exact ENNReal.div_lt_top hx.ne (by norm_num)
  have hlevel (t : ℝ) :
      {x | ENNReal.ofReal t < maximal r f x / 2} =
        {x | ENNReal.ofReal (2 * t) < maximal r f x} := by
    ext x
    change ENNReal.ofReal t < maximal r f x / 2 ↔
      ENNReal.ofReal (2 * t) < maximal r f x
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  have hpoint (t : ℝ) (ht : 0 < t) :
      volume {x | ENNReal.ofReal t < maximal r f x / 2} *
          ENNReal.ofReal (t ^ (p - 1)) ≤
        16 * ((∫⁻ x in {x | ENNReal.ofReal t < f x}, f x) *
          ENNReal.ofReal (t ^ (p - 2))) := by
    rw [hlevel]
    have htstep : t ^ (p - 1) = t * t ^ (p - 2) := by
      calc
        _ = t ^ (1 + (p - 2)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add ht, Real.rpow_one]
    rw [htstep, ENNReal.ofReal_mul ht.le]
    calc
      _ = (ENNReal.ofReal t *
          volume {x | ENNReal.ofReal (2 * t) < maximal r f x}) *
          ENNReal.ofReal (t ^ (p - 2)) := by ring
      _ ≤ (16 * ∫⁻ x in {x | ENNReal.ofReal t < f x}, f x) *
          ENNReal.ofReal (t ^ (p - 2)) := by
        gcongr 1
        exact mul_measure_superlevel_le_truncated r hr f ht
      _ = _ := by ring
  have htail := lintegral_rpow_eq_lintegral_truncated volume hf hfp hp
  have hcoef₀ : ENNReal.ofReal (p - 1) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp))
  have htail' : (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | ENNReal.ofReal t < f x}, f x) * ENNReal.ofReal (t ^ (p - 2))) =
      (∫⁻ x, f x ^ p) / ENNReal.ofReal (p - 1) := by
    rw [htail, mul_comm (ENNReal.ofReal (p - 1)),
      ENNReal.mul_div_cancel_right hcoef₀ ENNReal.ofReal_ne_top]
  have hhalf : (∫⁻ x, (maximal r f x / 2) ^ p) ≤
      (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1)) * ∫⁻ x, f x ^ p := by
    rw [lintegral_rpow_eq_lintegral_superlevel volume (hMm.div_const 2) hMhalf hp₀]
    calc
      _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          16 * ((∫⁻ x in {x | ENNReal.ofReal t < f x}, f x) *
            ENNReal.ofReal (t ^ (p - 2))) := by
        gcongr 1
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hpoint t ht
      _ = _ := by
        rw [lintegral_const_mul' 16 _ (by norm_num), htail']
        simp only [div_eq_mul_inv]
        ring
  calc
    _ = (2 : ℝ≥0∞) ^ p * ∫⁻ x, (maximal r f x / 2) ^ p := by
      rw [← lintegral_const_mul _ ((hMm.div_const 2).pow_const p)]
      apply lintegral_congr
      intro x
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
        ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

/-- Maximal averages preserve pointwise order. -/
theorem maximal_mono {ι : Type*} (r : ι → ℝ) {f g : Plane → ℝ≥0∞}
    (hfg : f ≤ g) : maximal r f ≤ maximal r g := by
  intro x
  exact iSup_mono fun _ ↦ ENNReal.div_le_div_right (lintegral_mono hfg) _

/-- Maximal averages commute with increasing countable suprema of measurable functions. -/
theorem maximal_iSup {ι : Type*} (r : ι → ℝ) {f : ℕ → Plane → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) (x : Plane) :
    maximal r (fun y ↦ ⨆ n, f n y) x = ⨆ n, maximal r (f n) x := by
  simp only [maximal]
  simp_rw [lintegral_iSup hf hmono, ENNReal.iSup_div]
  exact iSup_comm

/-- The strong maximal bound holds for all measurable functions, with no L1 premise. -/
theorem lintegral_maximal_rpow_le {ι : Type*} (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {f : Plane → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, maximal r f x ^ p) ≤
      (2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1)) *
        ∫⁻ x, f x ^ p := by
  classical
  let g : ℕ → Plane → ℝ≥0∞ := fun n ↦ (ball (0 : Plane) (n : ℝ)).indicator (fun x ↦ min (f x) n)
  have hgm (n : ℕ) : Measurable (g n) := (hf.inf measurable_const).indicator measurableSet_ball
  have hgle (n : ℕ) : g n ≤ f := by
    intro x
    by_cases hx : x ∈ ball (0 : Plane) (n : ℝ)
    · simpa only [g, indicator_of_mem hx] using min_le_left (f x) (n : ℝ≥0∞)
    · simp only [g, indicator_of_notMem hx]
      exact zero_le
  have hmono : Monotone g := by
    intro m n hmn x
    by_cases hx : x ∈ ball (0 : Plane) (m : ℝ)
    · have hxn := ball_subset_ball (Nat.cast_le.mpr hmn) hx
      simp only [g, indicator_of_mem hx, indicator_of_mem hxn]
      exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
    · simp only [g, indicator_of_notMem hx]
      exact zero_le
  have hgfin (n : ℕ) : (∫⁻ x, g n x) < ⊤ := by
    have hbound : (∫⁻ x, g n x) ≤ (n : ℝ≥0∞) * volume (ball (0 : Plane) n) := by
      calc
        _ ≤ ∫⁻ x, (ball (0 : Plane) (n : ℝ)).indicator (fun _ ↦ (n : ℝ≥0∞)) x := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ ball (0 : Plane) (n : ℝ)
          · simpa only [g, indicator_of_mem hx] using min_le_right (f x) (n : ℝ≥0∞)
          · simp only [g, indicator_of_notMem hx, le_refl]
        _ = _ := by rw [lintegral_indicator measurableSet_ball]; simp
    apply hbound.trans_lt
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  have hsup (x : Plane) : (⨆ n, g n x) = f x := by
    apply le_antisymm (iSup_le fun n ↦ hgle n x)
    have hmin (n : ℕ) : min (f x) (n : ℝ≥0∞) ≤ ⨆ k, g k x := by
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      have hxm : x ∈ ball (0 : Plane) (max n k : ℕ) := by
        rw [mem_ball_zero_iff]
        exact hk.trans_le (Nat.cast_le.mpr (le_max_right n k))
      calc
        _ ≤ min (f x) (max n k : ℕ) := min_le_min le_rfl (Nat.cast_le.mpr (le_max_left n k))
        _ = g (max n k) x := by simp only [g, indicator_of_mem hxm]
        _ ≤ _ := le_iSup (fun k ↦ g k x) (max n k)
    have heq : (⨆ n : ℕ, min (f x) (n : ℝ≥0∞)) = f x := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [← heq]
    exact iSup_le hmin
  have hMsup (x : Plane) : maximal r f x = ⨆ n, maximal r (g n) x := by
    rw [← maximal_iSup r hgm hmono]
    simp_rw [hsup]
  have hMmono : Monotone fun n x ↦ maximal r (g n) x ^ p := by
    intro m n hmn x
    exact ENNReal.rpow_le_rpow (maximal_mono r (hmono hmn) x)
      (lt_trans zero_lt_one hp).le
  calc
    _ = ∫⁻ x, ⨆ n, maximal r (g n) x ^ p := by
      apply lintegral_congr
      intro x
      rw [hMsup]
      exact (ENNReal.orderIsoRpow p (lt_trans zero_lt_one hp)).map_iSup _
    _ = ⨆ n, ∫⁻ x, maximal r (g n) x ^ p :=
      lintegral_iSup (fun n ↦
        (lowerSemicontinuous_maximal r hr (hgm n)).measurable.pow_const p) hMmono
    _ ≤ _ := by
      apply iSup_le
      intro n
      calc
        _ ≤ _ := lintegral_maximal_rpow_le_of_lintegral_lt_top r hr (hgm n) (hgfin n) hp
        _ ≤ _ := by
          gcongr with x
          exact hgle n x

/-- Changing an input on a null set leaves EVERY ball integral and maximal value unchanged. -/
theorem maximal_congr_ae {ι : Type*} (r : ι → ℝ) {f g : Plane → ℝ≥0∞}
    (hfg : f =ᵐ[volume] g) : maximal r f = maximal r g := by
  funext x
  apply iSup_congr
  intro i
  congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae hfg)

/-- The all-ball maximal function is measurable even for an AE-measurable representative. -/
theorem measurable_maximal_of_aemeasurable {ι : Type*} (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {f : Plane → ℝ≥0∞} (hf : AEMeasurable f volume) :
    Measurable (maximal r f) := by
  rw [maximal_congr_ae r hf.ae_eq_mk]
  exact measurable_maximal r hr hf.measurable_mk

/-- The strong power estimate is insensitive to arbitrary null changes of the input. -/
theorem lintegral_maximal_rpow_le_of_aemeasurable {ι : Type*} (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {f : Plane → ℝ≥0∞} (hf : AEMeasurable f volume)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, maximal r f x ^ p) ≤
      (2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1)) *
        ∫⁻ x, f x ^ p := by
  have hi : (∫⁻ x, f x ^ p) = ∫⁻ x, hf.mk f x ^ p :=
    lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun z ↦ z ^ p))
  rw [maximal_congr_ae r hf.ae_eq_mk, hi]
  exact lintegral_maximal_rpow_le r hr hf.measurable_mk hp

/-- The power constant is finite for p>1, independently of the input and radius family. -/
theorem power_coefficient_lt_top {p : ℝ} (hp : 1 < p) :
    (2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1)) < ⊤ := by
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (lt_trans zero_lt_one hp).le (by norm_num))
    (ENNReal.div_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top).ne (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp))))

/-- Genuine strong Lp boundedness, including finite output norm, for any family of positive radii.
No global L1 premise is used. -/
theorem memLp_maximal {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {p : ℝ} (hp : 1 < p) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (maximal r f) (ENNReal.ofReal p) volume ∧
      eLpNorm (maximal r f) (ENNReal.ofReal p) volume ≤
        ((2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1))) ^ (1 / p) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpz : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hfm := hf.aestronglyMeasurable.aemeasurable
  have hMm := measurable_maximal_of_aemeasurable r hr hfm
  have hb := lintegral_maximal_rpow_le_of_aemeasurable r hr hfm hp
  have hfi : (∫⁻ x, f x ^ p) < ⊤ := by
    simpa only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hpz ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  have hMi : (∫⁻ x, maximal r f x ^ p) < ⊤ :=
    hb.trans_lt (ENNReal.mul_lt_top (power_coefficient_lt_top hp) hfi)
  have hnorm : eLpNorm (maximal r f) (ENNReal.ofReal p) volume ≤
      ((2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hpz ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, enorm_eq_self]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p)]
    exact ENNReal.rpow_le_rpow hb (by positivity)
  refine ⟨⟨hMm.aestronglyMeasurable, ?_⟩, hnorm⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hpz ENNReal.ofReal_ne_top]
  simpa only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le] using hMi

/-- All positive radii, not just a countable selected set, satisfy the same strong bound. -/
theorem memLp_centered {p : ℝ} (hp : 1 < p) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (centered f) (ENNReal.ofReal p) volume ∧
      eLpNorm (centered f) (ENNReal.ofReal p) volume ≤
        ((2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1))) ^ (1 / p) *
          eLpNorm f (ENNReal.ofReal p) volume :=
  memLp_maximal (fun r : Ioi (0 : ℝ) ↦ r.val) (fun r ↦ r.property) hp hf

/-- Actual maximal values are finite a.e. for all real p>1 Lp data, even without global L1. -/
theorem ae_centered_lt_top_of_memLp {p : ℝ} (hp : 1 < p) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal p) volume) : ∀ᵐ x, centered f x < ⊤ := by
  have hM := (memLp_centered hp hf).1
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpz : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hMm := measurable_maximal_of_aemeasurable
    (fun r : Ioi (0 : ℝ) ↦ r.val) (fun r ↦ r.property) hf.aestronglyMeasurable.aemeasurable
  have hi : (∫⁻ x, centered f x ^ p) < ⊤ := by
    simpa only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hpz ENNReal.ofReal_ne_top hM.eLpNorm_lt_top
  have hpow : ∀ᵐ x, centered f x ^ p < ⊤ :=
    ae_lt_top (hMm.pow_const p) hi.ne
  filter_upwards [hpow] with x hx
  by_contra hn
  have he : centered f x = ⊤ := not_lt_top_iff.mp hn
  simp [he, ENNReal.top_rpow_of_pos hp0] at hx

/-- The real maximal representative, with its finiteness justified separately by the Lp theorem. -/
def realCentered (f : Plane → ℝ≥0∞) (x : Plane) : ℝ := (centered f x).toReal

/-- Genuine Lp and norm control for the real maximal representative. Its extended values are
proved finite a.e. before using toReal to identify the norm. -/
theorem memLp_realCentered {p : ℝ} (hp : 1 < p) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (realCentered f) (ENNReal.ofReal p) volume ∧
      eLpNorm (realCentered f) (ENNReal.ofReal p) volume ≤
        ((2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1))) ^ (1 / p) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  have hM := memLp_centered hp hf
  have hfinite := ae_centered_lt_top_of_memLp hp hf
  have hmeas := measurable_maximal_of_aemeasurable
    (fun r : Ioi (0 : ℝ) ↦ r.val) (fun r ↦ r.property) hf.aestronglyMeasurable.aemeasurable
  have he : ∀ᵐ x, ‖centered f x‖ₑ = ‖realCentered f x‖ₑ := by
    filter_upwards [hfinite] with x hx
    simp only [enorm_eq_self, realCentered, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  exact ⟨hM.1.congr_enorm hmeas.ennreal_toReal.aestronglyMeasurable he,
    (eLpNorm_congr_enorm_ae he).symm.trans_le hM.2⟩

/-- The finite real operator norm factor depends only on p, not on the input or its L1 norm. -/
def normConstant (p : ℝ) : ℝ :=
  (((2 : ℝ≥0∞) ^ p * (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1))) ^ (1 / p)).toReal

/-- Explicit finite real value of the strong operator constant. -/
theorem normConstant_eq {p : ℝ} (hp : 1 < p) :
    normConstant p = 2 * (16 * p / (p - 1)) ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  unfold normConstant
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_pos.mpr hp).le]
  norm_num only [ENNReal.toReal_ofNat]
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (by positivity),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The constant cannot vanish through ENNReal totalization: it is genuinely positive. -/
theorem normConstant_pos {p : ℝ} (hp : 1 < p) : 0 < normConstant p := by
  rw [normConstant_eq hp]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)

/-- A real norm bound, with genuine finite input/output Lp norms. -/
theorem norm_realCentered_le {p : ℝ} (hp : 1 < p) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm (realCentered f) (ENNReal.ofReal p) volume).toReal ≤
      normConstant p * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hM := memLp_realCentered hp hf
  have hc : ((2 : ℝ≥0∞) ^ p *
      (16 * ENNReal.ofReal p / ENNReal.ofReal (p - 1))) ^ (1 / p) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) (power_coefficient_lt_top hp).ne
  have hright := ENNReal.mul_lt_top hc hf.eLpNorm_lt_top
  have hle := (ENNReal.toReal_le_toReal hM.1.eLpNorm_ne_top hright.ne).mpr hM.2
  simpa only [ENNReal.toReal_mul, normConstant] using hle

/-- The centered all-radius maximal function of a genuine Lp norm density is itself in Lp. -/
theorem memLp_realCentered_enorm {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 1 < p) {f : Plane → E} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (realCentered (fun y ↦ ‖f y‖ₑ)) (ENNReal.ofReal p) volume ∧
      (eLpNorm (realCentered (fun y ↦ ‖f y‖ₑ)) (ENNReal.ofReal p) volume).toReal ≤
        normConstant p * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hn := memLp_realCentered hp hf.enorm
  refine ⟨hn.1, ?_⟩
  simpa only [eLpNorm_enorm] using norm_realCentered_le hp hf.enorm

/-- Every actual ball has a genuine L1 norm density for Lp data (p>1), independently of
whether the density is globally in L1. This justifies the actual averages used above. -/
theorem integrableOn_norm_ball {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 1 < p) {f : Plane → E} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x : Plane) (R : ℝ) : IntegrableOn (fun y ↦ ‖f y‖) (ball x R) volume := by
  have : IsFiniteMeasure (volume.restrict (ball x R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact (hf.norm.restrict (ball x R)).integrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le)

/-- On one common conull set of centers, the REAL normalized integral over EVERY positive
ball is bounded by the actual finite real maximal representative. Ball integrability is proved
for every center and radius, not inferred from a totalized integral. -/
theorem ae_ball_average_norm_le {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 1 < p) {f : Plane → E} (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x, ∀ R : ℝ, 0 < R →
      (∫ y in ball x R, ‖f y‖) / (volume (ball x R)).toReal ≤
        realCentered (fun y ↦ ‖f y‖ₑ) x := by
  filter_upwards [ae_centered_lt_top_of_memLp hp hf.enorm] with x hx
  intro R hR
  have hi := integrableOn_norm_ball hp hf x R
  have hb := lintegral_ball_le_centered (fun y ↦ ‖f y‖ₑ) x hR
  have hright : volume (ball x R) * centered (fun y ↦ ‖f y‖ₑ) x ≠ ⊤ :=
    ENNReal.mul_ne_top measure_ball_ne_top hx.ne
  have ht := ENNReal.toReal_mono hright hb
  have hlin := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun y ↦ norm_nonneg (f y))
  simp only [ofReal_norm] at hlin
  rw [ENNReal.toReal_mul, ← hlin,
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ norm_nonneg (f y))] at ht
  have hv : 0 < (volume (ball x R)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x hR).ne' measure_ball_ne_top
  exact (div_le_iff₀ hv).mpr (by simpa only [realCentered, mul_comm] using ht)

end EulerLean.PlaneMaximal
