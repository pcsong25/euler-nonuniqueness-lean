import EulerLean.Euler.SmoothL1L2Approximation
import EulerLean.Euler.WeightedLpInterpolation

/-!
# One actual smooth compact approximation in L1, Lq and L2

For a real source in L1 intersection Lq, q>2, the existing smooth compact
approximation on each cutoff is chosen with BOTH endpoint errors small.
The genuine q-power cutoff dominated-convergence proof supplies the Lq
error; interpolation then gives L2 convergence of the SAME sequence.
No compact support, height or mean-zero hypothesis is imposed on the datum.
This is an approximation theorem, not a weak-derivative identification.
-/

noncomputable section
namespace EulerLean.Euler.SmoothL1LqApproximation
open Set Filter MeasureTheory SmoothL1L2Approximation
open scoped ENNReal Topology

theorem memLp_two {q : ℝ} (hq : 2 < q) {f : Plane → ℝ}
    (hf1 : MemLp f 1 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) : MemLp f 2 volume := by
  simpa only [ENNReal.ofReal_ofNat] using
    memLp_source_interpolation (p := 2) (by norm_num) hq hf1 hfq

theorem tendsto_integral_rpow_error {q : ℝ} (hq : 0 < q) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    Tendsto (fun n => ∫ x : Plane, ‖f x - truncate f n x‖ ^ q) atTop (𝓝 0) := by
  have hi : Integrable (fun x : Plane => ‖f x‖ ^ q) volume := by
    simpa only [ENNReal.toReal_ofReal hq.le] using
      (integrable_norm_rpow_iff hf.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mpr hf
  have hd := tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (x : Plane) => ‖f x - truncate f n x‖ ^ q)
    (fun x : Plane => ‖f x‖ ^ q)
    (fun n => by
      have hm : AEStronglyMeasurable (fun x : Plane => ‖f x - truncate f n x‖) volume := by
        simpa only [Pi.sub_apply] using (hf.sub (memLp_truncate hf n)).aestronglyMeasurable.norm
      exact (Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hm) hi
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_error_le f n x) hq.le)
    (f := fun _ : Plane => (0 : ℝ)) (Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' ((eventually_truncate_eq f x).mono fun n hn => by
        change 0 = ‖f x - truncate f n x‖ ^ q
        rw [hn, sub_self, norm_zero, Real.zero_rpow hq.ne']))
  simpa only [integral_zero] using hd

theorem tendsto_norm_q_error {q : ℝ} (hq : 0 < q) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    Tendsto (fun n => (eLpNorm (f - truncate f n) (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
  have he (n : ℕ) : (eLpNorm (f - truncate f n) (ENNReal.ofReal q) volume).toReal =
      (∫ x : Plane, ‖f x - truncate f n x‖ ^ q) ^ (1 / q) := by
    simpa only [Pi.sub_apply] using
      eLpNorm_toReal_eq_integral_rpow hq (hf.sub (memLp_truncate hf n))
  have ht := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q)).continuousAt.tendsto.comp
    (tendsto_integral_rpow_error hq hf)
  simpa only [he, Function.comp_def, Real.zero_rpow (by positivity : (1 / q : ℝ) ≠ 0)] using ht

theorem exists_smooth_sequence {q : ℝ} (hq : 2 < q) {f : Plane → ℝ}
    (hf1 : MemLp f 1 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    ∃ (g : ℕ → Plane → ℝ) (_hg1 : ∀ n, MemLp (g n) 1 volume)
      (_hgq : ∀ n, MemLp (g n) (ENNReal.ofReal q) volume) (hg2 : ∀ n, MemLp (g n) 2 volume),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      Tendsto (fun n => (eLpNorm (f - g n) 1 volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (f - g n) (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (hg2 n).toLp (g n)) atTop (𝓝 ((memLp_two hq hf1 hfq).toLp f)) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have ha (n : ℕ) : ∃ g : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (eLpNorm (truncate f n - g) 1 volume).toReal < 1 / ((n : ℝ) + 1) ∧
      (eLpNorm (truncate f n - g) (ENNReal.ofReal q) volume).toReal < 1 / ((n : ℝ) + 1) :=
    exists_smooth_compact_approx_one_and_q hq1 (by positivity) (memLp_truncate hfq n)
      (Eventually.of_forall fun _ hx => truncate_zero_outside f n hx) (by positivity)
  choose g hgs hgc he1 heq using ha
  have hg1 (n : ℕ) : MemLp (g n) 1 volume := (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  have hgq (n : ℕ) : MemLp (g n) (ENNReal.ofReal q) volume :=
    (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  have hg2 (n : ℕ) : MemLp (g n) 2 volume := (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  have herr1 : Tendsto (fun n => (eLpNorm (f - g n) 1 volume).toReal) atTop (𝓝 0) := by
    have hlim := (tendsto_norm_one_error hf1).add tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [zero_add] at hlim
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n =>
      (eLpNorm_toReal_sub_triangle le_rfl hf1 (memLp_truncate hf1 n) (hg1 n)).trans
        (add_le_add le_rfl (he1 n).le)) hlim
  have herrq : Tendsto (fun n => (eLpNorm (f - g n) (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
    have hlim := (tendsto_norm_q_error hq0 hfq).add tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [zero_add] at hlim
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n =>
      (eLpNorm_toReal_sub_triangle (one_le_ofReal_of_one_lt (by linarith))
        hfq (memLp_truncate hfq n) (hgq n)).trans (add_le_add le_rfl (heq n).le)) hlim
  have herr2 : Tendsto (fun n => (eLpNorm (f - g n) 2 volume).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_ofNat] using tendsto_eLpNorm_toReal_source_interpolation
      (p := 2) (by norm_num) hq (fun n => hf1.sub (hg1 n)) (fun n => hfq.sub (hgq n)) herr1 herrq
  refine ⟨g, hg1, hgq, hg2, hgs, hgc, herr1, herrq, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he (n : ℕ) : dist ((hg2 n).toLp (g n)) ((memLp_two hq hf1 hfq).toLp f) =
      (eLpNorm (f - g n) 2 volume).toReal := by
    rw [Lp.dist_edist, Lp.edist_toLp_toLp, eLpNorm_sub_comm]
  simpa only [he] using herr2

end EulerLean.Euler.SmoothL1LqApproximation
