import EulerLean.Euler.CalderonZygmundWeakOne
import EulerLean.Euler.CompositionConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One actual smooth sequence converging in both L1 and L2

Only genuine real L1 and L2 membership is assumed. Spatial smooth cutoffs
have radii tending to infinity. Their actual errors are dominated by the
original integrable norm and squared norm, respectively. Genuine DCT gives
both tail limits, including the L2 norm limit through its actual square
integral. No compact support, height bound, density sequence or convergence
assertion is supplied as an input.

For each cutoff, the proved simultaneous compact L1/Lq approximation at
q=2 supplies ONE smooth compact function. True finite-Lp triangle
inequalities combine those errors with the actual cutoff tails. The SAME
sequence therefore converges in the actual complete L1 and L2 quotient
spaces, to the SAME original representative class.

This is an approximation result, not an operator weak-type, interpolation
or physical rough-gradient assertion.
-/

noncomputable section
namespace EulerLean.Euler.SmoothL1L2Approximation
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def bump (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := (n : ℝ) + 1
  rOut := (n : ℝ) + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def truncate (f : Plane → ℝ) (n : ℕ) (x : Plane) : ℝ := bump n x * f x

theorem memLp_truncate {p : ℝ≥0∞} {f : Plane → ℝ} (hf : MemLp f p volume) (n : ℕ) :
    MemLp (truncate f n) p volume := by
  apply hf.mono ((bump n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖bump n x * f x‖ ≤ ‖f x‖
  rw [norm_mul, Real.norm_of_nonneg (bump n).nonneg]
  exact (mul_le_mul_of_nonneg_right (bump n).le_one (norm_nonneg _)).trans_eq (one_mul _)

theorem truncate_zero_outside (f : Plane → ℝ) (n : ℕ) {x : Plane}
    (hx : x ∉ ball 0 ((n : ℝ) + 2)) : truncate f n x = 0 := by
  have h := (bump n).zero_of_le_dist (le_of_not_gt hx)
  simp only [truncate, h, zero_mul]

theorem eventually_truncate_eq (f : Plane → ℝ) (x : Plane) :
    ∀ᶠ n : ℕ in atTop, truncate f n x = f x := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxn : ‖x‖ ≤ (n : ℝ) + 1 := by exact hN.trans (by exact_mod_cast (by omega : N ≤ n + 1))
  have he : bump n x = 1 := (bump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, bump] using hxn)
  simp only [truncate, he, one_mul]

theorem norm_error_le (f : Plane → ℝ) (n : ℕ) (x : Plane) : ‖f x - truncate f n x‖ ≤ ‖f x‖ := by
  have he : f x - truncate f n x = (1 - bump n x) * f x := by unfold truncate; ring
  rw [he, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (bump n).le_one)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (bump n).nonneg) (norm_nonneg _)).trans_eq (one_mul _)

theorem tendsto_integral_norm_error {f : Plane → ℝ} (hf : MemLp f 1 volume) :
    Tendsto (fun n => ∫ x : Plane, ‖f x - truncate f n x‖) atTop (𝓝 0) := by
  have hi := memLp_one_iff_integrable.mp hf
  have hd := tendsto_integral_of_dominated_convergence (F := fun (n : ℕ) (x : Plane) => ‖f x - truncate f n x‖)
    (fun x : Plane => ‖f x‖)
    (fun n => by simpa only [Pi.sub_apply] using (hf.sub (memLp_truncate hf n)).aestronglyMeasurable.norm) hi.norm
    (fun n => Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using norm_error_le f n x)
    (f := fun _ : Plane => (0 : ℝ)) (Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' ((eventually_truncate_eq f x).mono fun n hn => by
        change 0 = ‖f x - truncate f n x‖
        rw [hn, sub_self, norm_zero]))
  simpa only [integral_zero] using hd

theorem tendsto_integral_sq_error {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ x : Plane, ‖f x - truncate f n x‖ ^ 2) atTop (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hd := tendsto_integral_of_dominated_convergence (F := fun (n : ℕ) (x : Plane) => ‖f x - truncate f n x‖ ^ 2)
    (fun x : Plane => ‖f x‖ ^ 2)
    (fun n => by
      have hm : AEStronglyMeasurable (fun x : Plane => ‖f x - truncate f n x‖) volume := by
        simpa only [Pi.sub_apply] using (hf.sub (memLp_truncate hf n)).aestronglyMeasurable.norm
      convert! hm.mul hm using 1
      funext x
      exact pow_two _) hi
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_error_le f n x) 2)
    (f := fun _ : Plane => (0 : ℝ)) (Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' ((eventually_truncate_eq f x).mono fun n hn => by
        change 0 = ‖f x - truncate f n x‖ ^ 2
        rw [hn, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]))
  simpa only [integral_zero] using hd

theorem tendsto_norm_one_error {f : Plane → ℝ} (hf : MemLp f 1 volume) :
    Tendsto (fun n => (eLpNorm (f - truncate f n) 1 volume).toReal) atTop (𝓝 0) := by
  have he (n : ℕ) := integral_norm_vorticity_eq_eLpNorm_one_toReal (hf.sub (memLp_truncate hf n))
  simpa only [← he, Pi.sub_apply] using tendsto_integral_norm_error hf

theorem tendsto_norm_two_error {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => (eLpNorm (f - truncate f n) 2 volume).toReal) atTop (𝓝 0) := by
  have he (n : ℕ) : Real.sqrt (∫ x : Plane, ‖f x - truncate f n x‖ ^ 2) =
      (eLpNorm (f - truncate f n) 2 volume).toReal := by
    have hi : (∫ x : Plane, ‖f x - truncate f n x‖ ^ 2) = (eLpNorm (f - truncate f n) 2 volume).toReal ^ 2 := by
      simpa only [Pi.sub_apply] using
        CalderonZygmundWeakOne.integral_norm_sq_eq_norm_two_sq (hf.sub (memLp_truncate hf n))
    rw [hi, Real.sqrt_sq ENNReal.toReal_nonneg]
  simpa only [Function.comp_def, he, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_integral_sq_error hf)

theorem exists_smooth_sequence {f : Plane → ℝ} (hf1 : MemLp f 1 volume) (hf2 : MemLp f 2 volume) :
    ∃ (g : ℕ → Plane → ℝ) (hg1 : ∀ n, MemLp (g n) 1 volume) (hg2 : ∀ n, MemLp (g n) 2 volume),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      Tendsto (fun n => (hg1 n).toLp (g n)) atTop (𝓝 (hf1.toLp f)) ∧
      Tendsto (fun n => (hg2 n).toLp (g n)) atTop (𝓝 (hf2.toLp f)) := by
  have ha (n : ℕ) : ∃ g : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (eLpNorm (truncate f n - g) 1 volume).toReal < 1 / ((n : ℝ) + 1) ∧
      (eLpNorm (truncate f n - g) 2 volume).toReal < 1 / ((n : ℝ) + 1) := by
    have hfn : MemLp (truncate f n) (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using memLp_truncate hf2 n
    simpa only [ENNReal.ofReal_ofNat] using exists_smooth_compact_approx_one_and_q
      (q := 2) (R := (n : ℝ) + 2) (by norm_num) (by positivity) hfn
      (Eventually.of_forall fun x hx => truncate_zero_outside f n hx)
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose g hgs hgc he1 he2 using ha
  have hg1 (n : ℕ) : MemLp (g n) 1 volume := (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  have hg2 (n : ℕ) : MemLp (g n) 2 volume := (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  have herr1 : Tendsto (fun n => (eLpNorm (f - g n) 1 volume).toReal) atTop (𝓝 0) := by
    have hlim := (tendsto_norm_one_error hf1).add tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [zero_add] at hlim
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) ?_ hlim
    intro n
    exact (eLpNorm_toReal_sub_triangle le_rfl hf1 (memLp_truncate hf1 n) (hg1 n)).trans
      (add_le_add le_rfl (he1 n).le)
  have herr2 : Tendsto (fun n => (eLpNorm (f - g n) 2 volume).toReal) atTop (𝓝 0) := by
    have hlim := (tendsto_norm_two_error hf2).add tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [zero_add] at hlim
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) ?_ hlim
    intro n
    exact (eLpNorm_toReal_sub_triangle (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf2 (memLp_truncate hf2 n) (hg2 n)).trans
      (add_le_add le_rfl (he2 n).le)
  refine ⟨g, hg1, hg2, hgs, hgc, ?_, ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have he (n : ℕ) : dist ((hg1 n).toLp (g n)) (hf1.toLp f) = (eLpNorm (f - g n) 1 volume).toReal := by
      rw [Lp.dist_edist, Lp.edist_toLp_toLp, eLpNorm_sub_comm]
    simpa only [he] using herr1
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have he (n : ℕ) : dist ((hg2 n).toLp (g n)) (hf2.toLp f) = (eLpNorm (f - g n) 2 volume).toReal := by
      rw [Lp.dist_edist, Lp.edist_toLp_toLp, eLpNorm_sub_comm]
    simpa only [he] using herr2

end EulerLean.Euler.SmoothL1L2Approximation
