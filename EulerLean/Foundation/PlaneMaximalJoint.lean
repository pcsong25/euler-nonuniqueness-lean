import EulerLean.Foundation.PlaneMaximalStrong
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Actual joint dyadic maximal densities and comparison with ALL balls

Source PDF p.66 requires a genuine jointly measurable maximal-gradient density
before measure-preserving pullback and Fubini. The countable dyadic radii here
are the actual positive real numbers 2^k, k in Z. Every R>0 lies below a dyadic
radius at most2R. Actual planar ball volume therefore proves the RAW ENNReal
bounds dyadic<=all-ball<=4*dyadic, before finiteness or toReal.

For a genuinely jointly measurable nonnegative extended input, each fixed-radius
ball integral is jointly measurable by primary parametric lower integration.
Only the COUNTABLE dyadic supremum is taken. No uncountable measurable-supremum
rule is used. The already proved strong Lq bound gives genuine output finiteness
for q>1 without global L1 input. That finiteness is proved BEFORE real values
and real norm bounds are identified.

For a jointly AE-measurable input, an actual measurable modification constructs
ONE jointly measurable real dyadic density. Reverse-free Fubini of the actual
product-AE modification equality proves that, for a.e. time, its WHOLE spatial
slice is pointwise the dyadic maximal of the ORIGINAL input slice. This follows
from actual null invariance of EVERY ball integral; no per-time-to-joint
measurability shortcut or assumed representative selection is used. The same
slice has genuine finite Lq norm with the fixed strong constant.

The actual weak-gradient pointwise/flow application is separate. These results
do not assert Sobolev flow existence or uniform inverse-flow convergence.
-/

noncomputable section
namespace EulerLean.PlaneMaximal
open MeasureTheory Measure Set Metric Filter
open scoped ENNReal Topology

def dyadicRadius (k : ℤ) : ℝ := (2 : ℝ) ^ k

theorem dyadicRadius_pos (k : ℤ) : 0 < dyadicRadius k := zpow_pos (by norm_num) k

def dyadic (f : Plane → ℝ≥0∞) : Plane → ℝ≥0∞ := maximal dyadicRadius f

/-- Every positive radius is enlarged by at most two to one actual dyadic radius. -/
theorem exists_dyadicRadius {R : ℝ} (hR : 0 < R) :
    ∃ k : ℤ, R ≤ dyadicRadius k ∧ dyadicRadius k ≤ 2 * R := by
  by_cases hR1 : 1 ≤ R
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hR1 (by norm_num : (1 : ℝ) < 2)
    refine ⟨((n + 1 : ℕ) : ℤ), ?_, ?_⟩
    · simpa only [dyadicRadius, zpow_natCast] using hn'.le
    · simpa only [dyadicRadius, zpow_natCast, pow_succ, mul_comm] using
        mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)
  · have hi : 1 ≤ R⁻¹ := (one_le_inv₀ hR).mpr (le_of_not_ge hR1)
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hi (by norm_num : (1 : ℝ) < 2)
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    have hmul : (2 : ℝ) ^ n * R ≤ 1 := by
      have h : (2 : ℝ) ^ n ≤ 1 / R := by simpa only [one_div] using hn
      exact (le_div_iff₀ hR).mp h
    have hmul' : 1 < 2 * (2 : ℝ) ^ n * R := by
      have h' : 1 / R < (2 : ℝ) ^ (n + 1) := by simpa only [one_div] using hn'
      have h := (div_lt_iff₀ hR).mp h'
      simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
    refine ⟨-(n : ℤ), ?_, ?_⟩
    · simp only [dyadicRadius, zpow_neg, zpow_natCast]
      rw [← one_div]
      exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hmul)
    · simp only [dyadicRadius, zpow_neg, zpow_natCast]
      rw [← one_div]
      exact (div_le_iff₀ hp).mpr (by nlinarith only [hmul'])

theorem dyadic_le_centered (f : Plane → ℝ≥0∞) (x : Plane) :
    dyadic f x ≤ centered f x := by
  apply iSup_le
  intro k
  exact le_iSup_of_le (⟨dyadicRadius k, dyadicRadius_pos k⟩ : Ioi (0 : ℝ)) le_rfl

/-- RAW ENNReal all-ball comparison, before any finiteness or toReal operation. -/
theorem centered_le_four_mul_dyadic (f : Plane → ℝ≥0∞) (x : Plane) :
    centered f x ≤ 4 * dyadic f x := by
  apply iSup_le
  intro R
  obtain ⟨k, hk, hk'⟩ := exists_dyadicRadius R.property
  have hvR : volume (ball x R.val) ≠ 0 := (measure_ball_pos volume x R.property).ne'
  have hvk : volume (ball x (dyadicRadius k)) ≠ 0 :=
    (measure_ball_pos volume x (dyadicRadius_pos k)).ne'
  have hint : (∫⁻ z in ball x (dyadicRadius k), f z) ≤
      volume (ball x (dyadicRadius k)) * dyadic f x := by
    exact (ENNReal.div_le_iff' hvk measure_ball_ne_top).mp (le_iSup
      (fun j : ℤ ↦ (∫⁻ z in ball x (dyadicRadius j), f z) /
        volume (ball x (dyadicRadius j))) k)
  have hvol : volume (ball x (dyadicRadius k)) ≤ 4 * volume (ball x R.val) := by
    rw [Complex.volume_ball, Complex.volume_ball]
    calc
      _ ≤ ENNReal.ofReal (2 * R.val) ^ 2 * (NNReal.pi : ℝ≥0∞) := by
        gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), mul_pow]; norm_num; ring
  apply (ENNReal.div_le_iff' hvR measure_ball_ne_top).mpr
  calc
    _ ≤ ∫⁻ z in ball x (dyadicRadius k), f z := lintegral_mono_set (ball_subset_ball hk)
    _ ≤ _ := hint
    _ ≤ (4 * volume (ball x R.val)) * dyadic f x := by gcongr
    _ = _ := by ring

/-- Actual strong-Lq membership and bound for the countable dyadic maximal function. -/
theorem memLp_dyadic {q : ℝ} (hq : 1 < q) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (dyadic f) (ENNReal.ofReal q) volume ∧
      eLpNorm (dyadic f) (ENNReal.ofReal q) volume ≤
        ((2 : ℝ≥0∞) ^ q * (16 * ENNReal.ofReal q / ENNReal.ofReal (q - 1))) ^ (1 / q) *
          eLpNorm f (ENNReal.ofReal q) volume :=
  memLp_maximal dyadicRadius dyadicRadius_pos hq hf

/-- Countable dyadic radii give genuine JOINT measurability by parametric lower integrals.
There is no uncountable measurable-supremum inference. -/
theorem measurable_dyadic_joint {A : Type*} [MeasurableSpace A]
    {f : A × Plane → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : A × Plane ↦ dyadic (fun z ↦ f (p.1, z)) p.2) := by
  classical
  apply Measurable.iSup
  intro k
  have hd : Measurable (fun q : (A × Plane) × Plane ↦ dist q.1.2 q.2) :=
    (measurable_snd.comp measurable_fst).dist measurable_snd
  have hm : Measurable (fun q : (A × Plane) × Plane ↦ f (q.1.1, q.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {q : (A × Plane) × Plane | dist q.1.2 q.2 < dyadicRadius k} :=
    measurableSet_lt hd measurable_const
  have hi : Measurable (fun q : (A × Plane) × Plane ↦
      (ball q.1.2 (dyadicRadius k)).indicator (fun z ↦ f (q.1.1, z)) q.2) := by
    have hite : Measurable (fun q : (A × Plane) × Plane ↦
        if dist q.1.2 q.2 < dyadicRadius k then f (q.1.1, q.2) else 0) :=
      hm.ite hs measurable_const
    convert hite using 1
    funext q
    by_cases hq : dist q.1.2 q.2 < dyadicRadius k
    · rw [indicator_of_mem (show q.2 ∈ ball q.1.2 (dyadicRadius k) by
        simpa only [mem_ball, dist_comm] using hq), if_pos hq]
    · rw [indicator_of_notMem (show q.2 ∉ ball q.1.2 (dyadicRadius k) by
        simpa only [mem_ball, dist_comm] using hq), if_neg hq]
  have h := hi.lintegral_prod_right' (ν := volume)
  simpa only [lintegral_indicator measurableSet_ball, Complex.volume_ball] using
    h.div_const (ENNReal.ofReal (dyadicRadius k) ^ 2 * (NNReal.pi : ℝ≥0∞))

/-- Genuine finite dyadic values are proved from Lq data before forming a real representative. -/
theorem ae_dyadic_lt_top_of_memLp {q : ℝ} (hq : 1 < q) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal q) volume) : ∀ᵐ x, dyadic f x < ⊤ := by
  filter_upwards [ae_centered_lt_top_of_memLp hq hf] with x hx
  exact (dyadic_le_centered f x).trans_lt hx

def realDyadic (f : Plane → ℝ≥0∞) (x : Plane) : ℝ := (dyadic f x).toReal

/-- A genuine finite real Lq norm, with the same strong constant as the all-ball maximal. -/
theorem memLp_realDyadic {q : ℝ} (hq : 1 < q) {f : Plane → ℝ≥0∞}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (realDyadic f) (ENNReal.ofReal q) volume ∧
      (eLpNorm (realDyadic f) (ENNReal.ofReal q) volume).toReal ≤
        normConstant q * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have hM := memLp_dyadic hq hf
  have hfinite := ae_dyadic_lt_top_of_memLp hq hf
  have hmeas := measurable_maximal_of_aemeasurable dyadicRadius dyadicRadius_pos
    hf.aestronglyMeasurable.aemeasurable
  have he : ∀ᵐ x, ‖dyadic f x‖ₑ = ‖realDyadic f x‖ₑ := by
    filter_upwards [hfinite] with x hx
    simp only [enorm_eq_self, realDyadic, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  have hmem := hM.1.congr_enorm hmeas.ennreal_toReal.aestronglyMeasurable he
  have hc : ((2 : ℝ≥0∞) ^ q *
      (16 * ENNReal.ofReal q / ENNReal.ofReal (q - 1))) ^ (1 / q) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) (power_coefficient_lt_top hq).ne
  have hb := (eLpNorm_congr_enorm_ae he).symm.trans_le hM.2
  have ht := (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top
    (ENNReal.mul_lt_top hc hf.eLpNorm_lt_top).ne).mpr hb
  refine ⟨hmem, ?_⟩
  change (eLpNorm (fun x ↦ (maximal dyadicRadius f x).toReal) (ENNReal.ofReal q) volume).toReal ≤ _
  simpa only [ENNReal.toReal_mul, normConstant] using ht

/-- The all-ball/dyadic comparison passes to real values ONLY after genuine finiteness. -/
theorem ae_realCentered_le_four_mul_realDyadic {q : ℝ} (hq : 1 < q)
    {f : Plane → ℝ≥0∞} (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∀ᵐ x, realCentered f x ≤ 4 * realDyadic f x := by
  filter_upwards [ae_dyadic_lt_top_of_memLp hq hf] with x hx
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) hx.ne)
    (centered_le_four_mul_dyadic f x)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, realCentered, realDyadic] using ht

/-- A joint measurable modification constructs a joint real dyadic maximal density.
For a.e. time it is POINTWISE the maximal of the original slice, with genuine Lq
finiteness and bound proved before any real norm is used. -/
theorem exists_joint_realDyadic {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A × Plane → ℝ≥0∞} (hf : AEMeasurable f (μ.prod volume))
    {q : ℝ} (hq : 1 < q)
    (hqf : ∀ᵐ t ∂μ, MemLp (fun z ↦ f (t, z)) (ENNReal.ofReal q) volume) :
    ∃ G : A × Plane → ℝ, Measurable G ∧ (∀ p, 0 ≤ G p) ∧
      ∀ᵐ t ∂μ, (∀ᵐ x, dyadic (fun z ↦ f (t, z)) x < ⊤) ∧
        (∀ x, G (t, x) = realDyadic (fun z ↦ f (t, z)) x) ∧
        MemLp (fun x ↦ G (t, x)) (ENNReal.ofReal q) volume ∧
        (eLpNorm (fun x ↦ G (t, x)) (ENNReal.ofReal q) volume).toReal ≤
          normConstant q * (eLpNorm (fun z ↦ f (t, z)) (ENNReal.ofReal q) volume).toReal := by
  let g : A × Plane → ℝ≥0∞ := hf.mk f
  let G : A × Plane → ℝ := fun p ↦ (dyadic (fun z ↦ g (p.1, z)) p.2).toReal
  refine ⟨G, (measurable_dyadic_joint hf.measurable_mk).ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hsections : ∀ᵐ t ∂μ, (fun z ↦ f (t, z)) =ᵐ[volume] (fun z ↦ g (t, z)) :=
    ae_ae_of_ae_prod hf.ae_eq_mk
  filter_upwards [hqf, hsections] with t hft heqt
  have heq : (fun x ↦ G (t, x)) = realDyadic (fun z ↦ f (t, z)) := by
    funext x
    change (dyadic (fun z ↦ g (t, z)) x).toReal = _
    rw [show dyadic (fun z ↦ g (t, z)) = dyadic (fun z ↦ f (t, z)) from
      maximal_congr_ae dyadicRadius heqt.symm]
    rfl
  refine ⟨ae_dyadic_lt_top_of_memLp hq hft, fun x ↦ congrFun heq x, ?_, ?_⟩
  · rw [heq]
    exact (memLp_realDyadic hq hft).1
  · rw [heq]
    exact (memLp_realDyadic hq hft).2

end EulerLean.PlaneMaximal
