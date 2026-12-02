/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.Plane
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-!
# Genuine weak-(1,1) plane-ball maximal estimates

This is an actual two-dimensional Hardy--Littlewood prerequisite for the
Sobolev inverse-flow argument in source PDF pp.65--66. Primary Vitali
covering selects a genuinely disjoint countable ball family. Fourfold
ball enlargement multiplies actual planar volume by 16, giving the raw
ENNReal weak bound. The total integral is proved finite before its real
value is used to derive a common radius bound. All ball denominators
are proved positive and finite before cancellation.

Translated ball integrals are lower semicontinuous by actual Fatou.
Thus even the supremum over ALL positive real radii is measurable for
measurable nonnegative input. Actual truncation gives the tail estimate,
and actual finite L1 integral gives finite maximal values a.e.
No strong-Lq maximal estimate, Sobolev pointwise inequality, logarithmic
flow estimate, flow existence or inverse convergence is asserted.

The minimal Vitali/Fatou/truncation proof pattern is adapted from the
READ-ONLY private LeanPDE revision
`188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, source
`PDE/Analysis/MeasureTheory/Maximal/Interval/Weak.lean`, full original SHA256
`7ee830f267b0b8864c5b93e6beced689070a928f533b941a04ec4e43f77e9db0`.
The Apache header is retained; full license is in
`LICENSES/LeanPDE-Apache-2.0.txt`. The one-dimensional interval geometry
is replaced by actual Euclidean-plane balls, the constant is 16 rather
than 4, and the selected-radius bound is derived from area proportional
to radius SQUARED. The redundant countable-radius measurability proof and
unused private tactic imports are omitted. Module/public syntax is
adapted to the locked4.33 toolchain; imports are primary mathlib only.
-/

noncomputable section
namespace EulerLean.PlaneMaximal
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

theorem mul_measure_le_lintegral_of_ball_averages {s : Set Plane} {r : Plane → ℝ}
    {R : ℝ} {a : ℝ≥0∞} (f : Plane → ℝ≥0∞)
    (hr : ∀ x ∈ s, 0 < r x) (hR : ∀ x ∈ s, r x ≤ R)
    (havg : ∀ x ∈ s, a * volume (ball x (r x)) ≤ ∫⁻ y in ball x (r x), f y) :
    a * volume s ≤ 16 * ∫⁻ y, f y := by
  obtain ⟨u, hus, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball s id r R hR 4 (by norm_num)
  have huc : u.Countable := hdisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => ⟨x, mem_ball_self (hr x (hus hx))⟩)
  have hsub : s ⊆ ⋃ x ∈ u, ball x (4 * r x) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    exact mem_iUnion₂.mpr ⟨y, hy, hxy (mem_ball_self (hr x hx))⟩
  have hscale (x : Plane) : volume (ball x (4 * r x)) = 16 * volume (ball x (r x)) := by
    simp only [Complex.volume_ball, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
    ring
  have hsum : (∑' x : u, ∫⁻ y in ball x.val (r x.val), f y) ≤ ∫⁻ y, f y := by
    have heq := lintegral_biUnion (μ := volume) huc (fun _ _ => measurableSet_ball) hdisj f
    simpa only [id_eq] using heq.symm.le.trans (setLIntegral_le_lintegral _ f)
  calc
    a * volume s ≤ a * (∑' x : u, volume (ball x.val (4 * r x.val))) := by
      gcongr
      exact (measure_mono hsub).trans (measure_biUnion_le volume huc _)
    _ = 16 * ∑' x : u, a * volume (ball x.val (r x.val)) := by
      simp_rw [hscale]
      rw [ENNReal.tsum_mul_left, ← mul_assoc, mul_comm a, mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ 16 * ∑' x : u, ∫⁻ y in ball x.val (r x.val), f y := by
      gcongr with x
      exact havg x.val (hus x.property)
    _ ≤ 16 * ∫⁻ y, f y := by gcongr

def maximal {ι : Type*} (r : ι → ℝ) (f : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  ⨆ i, (∫⁻ y in ball x (r i), f y) / volume (ball x (r i))

theorem mul_measure_superlevel_le {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (f : Plane → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * volume {x | ENNReal.ofReal a < maximal r f x} ≤ 16 * ∫⁻ y, f y := by
  classical
  by_cases htop : (∫⁻ y, f y) = ⊤
  · simp [htop]
  let s := {x | ENNReal.ofReal a < maximal r f x}
  have hex (x : Plane) (hx : x ∈ s) :
      ∃ i, ENNReal.ofReal a < (∫⁻ y in ball x (r i), f y) / volume (ball x (r i)) :=
    lt_iSup_iff.mp hx
  let ρ : Plane → ℝ := fun x => if hx : x ∈ s then r (Classical.choose (hex x hx)) else 1
  have hρ (x : Plane) (hx : x ∈ s) : 0 < ρ x := by
    dsimp [ρ]
    rw [dif_pos hx]
    exact hr _
  have havg (x : Plane) (hx : x ∈ s) :
      ENNReal.ofReal a * volume (ball x (ρ x)) ≤ ∫⁻ y in ball x (ρ x), f y := by
    have hchoice := Classical.choose_spec (hex x hx)
    have hvol₀ : volume (ball x (r (Classical.choose (hex x hx)))) ≠ 0 := by
      rw [Complex.volume_ball]
      exact mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (hr _)).ne')
        (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hvol₀)
      (Or.inl (measure_ball_ne_top : volume (ball x (r (Classical.choose (hex x hx)))) ≠ ⊤))).mp hchoice
    simpa only [ρ, dif_pos hx] using hmul.le
  have hbound (x : Plane) (hx : x ∈ s) : ρ x ≤ 1 + (∫⁻ y, f y).toReal / (a * Real.pi) := by
    have hle := ENNReal.toReal_mono htop ((havg x hx).trans (setLIntegral_le_lintegral _ f))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hρ x hx).le] at hle
    simp only [ENNReal.coe_toReal, NNReal.coe_real_pi] at hle
    have hsquare : ρ x ^ 2 ≤ (∫⁻ y, f y).toReal / (a * Real.pi) := by
      apply (le_div_iff₀ (mul_pos ha Real.pi_pos)).mpr
      nlinarith only [hle]
    nlinarith [sq_nonneg (ρ x - 1 / 2)]
  exact mul_measure_le_lintegral_of_ball_averages f hρ hbound havg

theorem lowerSemicontinuous_ball_lintegral {f : Plane → ℝ≥0∞} (hf : Measurable f) (r : ℝ) :
    LowerSemicontinuous (fun x => ∫⁻ y in ball x r, f y) := by
  classical
  let F : Plane → Plane → ℝ≥0∞ := fun x y => (ball x r).indicator f y
  have hFm (x : Plane) : Measurable (F x) := hf.indicator measurableSet_ball
  have hFl (y : Plane) : LowerSemicontinuous (fun x => F x y) := by
    have h := (isOpen_ball (x := y) (ε := r)).lowerSemicontinuous_indicator
      (show (0 : ℝ≥0∞) ≤ f y from zero_le)
    convert h using 1
    ext x
    dsimp only [F]
    simp only [indicator_apply, mem_ball, dist_comm]
  have hresult : LowerSemicontinuous (fun x => ∫⁻ y, F x y) := by
    rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    calc
      _ ≤ ∫⁻ y, liminf (fun z => F z y) (𝓝 x) := lintegral_mono (fun y => (hFl y).le_liminf x)
      _ ≤ _ := lintegral_liminf_le hFm
  simpa only [F, lintegral_indicator measurableSet_ball] using hresult

theorem lowerSemicontinuous_maximal {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) : LowerSemicontinuous (maximal r f) := by
  unfold maximal
  apply lowerSemicontinuous_iSup
  intro i
  simp only [Complex.volume_ball]
  have hden : ENNReal.ofReal (r i) ^ 2 * (NNReal.pi : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (hr i)).ne')
      (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')
  exact (ENNReal.continuous_div_const _ hden).comp_lowerSemicontinuous
    (lowerSemicontinuous_ball_lintegral hf (r i)) (fun _ _ h => ENNReal.div_le_div_right h _)

theorem measurable_maximal {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) : Measurable (maximal r f) :=
  (lowerSemicontinuous_maximal r hr hf).measurable

theorem maximal_le_truncated_add {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (f : Plane → ℝ≥0∞) (c : ℝ≥0∞) (x : Plane) :
    maximal r f x ≤ maximal r ({y | c < f y}.indicator f) x + c := by
  let g := {y | c < f y}.indicator f
  have hfg (y : Plane) : f y ≤ g y + c := by
    by_cases hy : c < f y
    · simp only [g, indicator_apply, mem_ofPred_eq, hy, ↓reduceIte]
      exact le_add_right le_rfl
    · simp only [g, indicator_apply, mem_ofPred_eq, hy, ↓reduceIte, zero_add]
      exact le_of_not_gt hy
  apply iSup_le
  intro i
  have hvol₀ : volume (ball x (r i)) ≠ 0 := (measure_ball_pos volume x (hr i)).ne'
  have hvol_top : volume (ball x (r i)) ≠ ⊤ := measure_ball_ne_top
  calc
    _ ≤ (∫⁻ y in ball x (r i), g y + c) / volume (ball x (r i)) :=
      ENNReal.div_le_div_right (lintegral_mono hfg) _
    _ = (∫⁻ y in ball x (r i), g y) / volume (ball x (r i)) + c := by
      rw [lintegral_add_right g measurable_const]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hvol₀ hvol_top]
    _ ≤ maximal r g x + c := by
      gcongr
      exact le_iSup (fun j => (∫⁻ y in ball x (r j), g y) / volume (ball x (r j))) i

theorem mul_measure_superlevel_le_truncated {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (f : Plane → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * volume {x | ENNReal.ofReal (2 * a) < maximal r f x} ≤
      16 * ∫⁻ y in {y | ENNReal.ofReal a < f y}, f y := by
  let g := {y | ENNReal.ofReal a < f y}.indicator f
  have hsub : {x | ENNReal.ofReal (2 * a) < maximal r f x} ⊆
      {x | ENNReal.ofReal a < maximal r g x} := by
    intro x hx
    by_contra hnot
    have hlow : maximal r g x ≤ ENNReal.ofReal a := le_of_not_gt hnot
    have hle : maximal r f x ≤ ENNReal.ofReal a + ENNReal.ofReal a :=
      (maximal_le_truncated_add r hr f (ENNReal.ofReal a) x).trans (add_le_add hlow le_rfl)
    have heq : ENNReal.ofReal a + ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
      rw [← ENNReal.ofReal_add ha.le ha.le, two_mul]
    rw [heq] at hle
    exact not_lt_of_ge hle hx
  calc
    _ ≤ ENNReal.ofReal a * volume {x | ENNReal.ofReal a < maximal r g x} := by
      gcongr
    _ ≤ 16 * ∫⁻ y, g y := mul_measure_superlevel_le r hr g ha
    _ ≤ _ := by
      gcongr 1
      exact lintegral_indicator_le f _

theorem ae_maximal_lt_top {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {f : Plane → ℝ≥0∞} (hfin : (∫⁻ y, f y) < ⊤) : ∀ᵐ x, maximal r f x < ⊤ := by
  have hbound (n : ℕ) : (n : ℝ≥0∞) * volume {x | maximal r f x = ⊤} ≤ 16 * ∫⁻ y, f y := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hsub : {x | maximal r f x = ⊤} ⊆ {x | ENNReal.ofReal (n : ℝ) < maximal r f x} := by
      intro x hx
      change maximal r f x = ⊤ at hx
      change ENNReal.ofReal (n : ℝ) < maximal r f x
      rw [hx]
      exact ENNReal.ofReal_lt_top
    calc
      _ ≤ ENNReal.ofReal (n : ℝ) * volume {x | ENNReal.ofReal (n : ℝ) < maximal r f x} := by
        have hm := measure_mono (μ := volume) hsub
        simp only [ENNReal.ofReal_natCast] at hm ⊢
        gcongr 1
      _ ≤ _ := mul_measure_superlevel_le r hr f (Nat.cast_pos.mpr hn)
  have htop : ⊤ * volume {x | maximal r f x = ⊤} ≤ 16 * ∫⁻ y, f y := by
    calc
      _ = (⨆ n : ℕ, (n : ℝ≥0∞)) * volume {x | maximal r f x = ⊤} := by rw [ENNReal.iSup_natCast]
      _ ≤ _ := by rw [ENNReal.iSup_mul]; exact iSup_le hbound
  have hzero : volume {x | maximal r f x = ⊤} = 0 := by
    by_contra hn
    rw [ENNReal.top_mul hn] at htop
    exact (ENNReal.mul_lt_top (by norm_num) hfin).not_ge htop
  simpa only [ae_iff, not_lt_top_iff] using hzero

def centered (f : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  maximal (fun r : Ioi (0 : ℝ) => r.val) f x

theorem centered_weak_one (f : Plane → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * volume {x | ENNReal.ofReal a < centered f x} ≤ 16 * ∫⁻ y, f y :=
  mul_measure_superlevel_le _ (fun r => r.property) f ha

theorem lowerSemicontinuous_centered {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    LowerSemicontinuous (centered f) := lowerSemicontinuous_maximal _ (fun r => r.property) hf

theorem measurable_centered {f : Plane → ℝ≥0∞} (hf : Measurable f) : Measurable (centered f) :=
  (lowerSemicontinuous_centered hf).measurable

theorem ae_centered_lt_top {f : Plane → ℝ≥0∞} (hfin : (∫⁻ y, f y) < ⊤) :
    ∀ᵐ x, centered f x < ⊤ := ae_maximal_lt_top _ (fun r => r.property) hfin

theorem lintegral_ball_le_centered (f : Plane → ℝ≥0∞) (x : Plane) {R : ℝ} (hR : 0 < R) :
    (∫⁻ y in ball x R, f y) ≤ volume (ball x R) * centered f x := by
  have hvol₀ : volume (ball x R) ≠ 0 := (measure_ball_pos volume x hR).ne'
  have hvoltop : volume (ball x R) ≠ ⊤ := measure_ball_ne_top
  rw [← ENNReal.div_le_iff' hvol₀ hvoltop]
  exact le_iSup (fun r : Ioi (0 : ℝ) => (∫⁻ y in ball x r.val, f y) / volume (ball x r.val)) ⟨R, hR⟩

end EulerLean.PlaneMaximal
