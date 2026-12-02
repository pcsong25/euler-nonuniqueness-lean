import EulerLean.Euler.RepresentedClosedTimeLimit
import EulerLean.Euler.SpacetimeVorticityL2

/-!
# Actual local spacetime-L2 convergence from uniform strong time paths

Source PDF65, passage after (6.6). Every individual continuous L2 class path
has a genuinely bounded norm on the compact closed time interval. Actual
joint measurability and RAW Tonelli therefore give product-L2 membership.
Uniform convergence of the actual time classes then supplies an arbitrarily
small section bound; the proved raw product estimate transfers that SAME
bound to the genuine spacetime difference. No spacetime convergence or
uniform pointwise velocity bound is assumed.

The final construction wrapper derives all paths, measurability and uniform
time convergence from the actual finite Euler family and preserves ONE
common subsequence before all branches and positive real observation radii.
The nonlinear tested momentum passage and weak PDE identification remain
separate. No global velocity-L2 statement is asserted.
-/

noncomputable section
namespace EulerLean.Euler.LocalSpacetimeVelocityConvergence

open Set Filter MeasureTheory BoundedEulerTimeAverages CanonicalLocalTimeCompactness
open scoped ENNReal Topology

def localMeasure (r : ℝ) : Measure (ℝ × Plane) :=
  timeMeasure.prod (volume.restrict (Metric.ball (0 : Plane) r))

variable {E : Type*} [NormedAddCommGroup E] {ν : Measure Plane} [SFinite ν]

/-- Compact continuous class paths and genuine joint measurability prove
product membership without a supplied uniform section-norm bound. -/
theorem memLp_prod_of_strong_path {f : ℝ → Plane → E}
    (hf : StrongLpPath f 2 (by norm_num) ν)
    (hm : AEStronglyMeasurable (Function.uncurry f) (timeMeasure.prod ν)) :
    MemLp (Function.uncurry f) 2 (timeMeasure.prod ν) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  apply (SpacetimeVorticityL2.memLp_prod_two_and_norm_le hm
    (by norm_num [timeMeasure, Measure.restrict_apply_univ]) (le_max_right M 0) ?_).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htm : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  refine ⟨hf.memLp t htm, ?_⟩
  have hb := hM (⟨t, htm⟩ : Time) (mem_univ _)
  have hb' : (eLpNorm (f t) 2 ν).toReal ≤ M := by simpa only [Lp.norm_toLp] using hb
  exact hb'.trans (le_max_left M 0)

/-- Uniform convergence of actual continuous time classes gives genuine
strong product-L2 convergence, with all membership guards derived first. -/
theorem spacetime_convergence_of_uniform {f : ℕ → ℝ → Plane → E} {g : ℝ → Plane → E}
    (hf : ∀ n, StrongLpPath (f n) 2 (by norm_num) ν)
    (hg : StrongLpPath g 2 (by norm_num) ν)
    (hfm : ∀ n, AEStronglyMeasurable (Function.uncurry (f n)) (timeMeasure.prod ν))
    (hgm : AEStronglyMeasurable (Function.uncurry g) (timeMeasure.prod ν))
    (hconv : TendstoUniformly
      (fun n (t : Time) => ((hf n).memLp t t.2).toLp (f n t))
      (fun t : Time => (hg.memLp t t.2).toLp (g t)) atTop) :
    (∀ n, MemLp (Function.uncurry (f n)) 2 (timeMeasure.prod ν)) ∧
      MemLp (Function.uncurry g) 2 (timeMeasure.prod ν) ∧
      Tendsto (fun n => (eLpNorm (fun p : ℝ × Plane => f n p.1 p.2 - g p.1 p.2)
        2 (timeMeasure.prod ν)).toReal) atTop (𝓝 0) := by
  have hfp (n : ℕ) := memLp_prod_of_strong_path (hf n) (hfm n)
  have hgp := memLp_prod_of_strong_path hg hgm
  refine ⟨hfp, hgp, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp hconv) (ε / 2) (by positivity)] with n hn
  have hs : ∀ᵐ t ∂timeMeasure,
      MemLp (fun x => f n t x - g t x) 2 ν ∧
        (eLpNorm (fun x => f n t x - g t x) 2 ν).toReal ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htm : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    refine ⟨((hf n).memLp t htm).sub (hg.memLp t htm), ?_⟩
    have hb := hn (⟨t, htm⟩ : Time)
    rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] at hb
    exact hb.le
  have hb := SpacetimeVorticityL2.memLp_prod_two_and_norm_le ((hfm n).sub hgm)
    (by norm_num [timeMeasure, Measure.restrict_apply_univ]) (by positivity : 0 ≤ ε / 2) hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hb.2.trans_lt (by linarith)

theorem constructed_spacetime_convergence {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    {R : ℝ} (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u)) {r : ℝ} (hr : 0 < r)
    (hconv : TendstoUniformly
      (fun n (t : Time) => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop) :
    (∀ n, MemLp (Function.uncurry (BoundedEulerFlow.field (w₀ n) R (X n))) 2 (localMeasure r)) ∧
      MemLp (Function.uncurry u) 2 (localMeasure r) ∧
      Tendsto (fun n => (eLpNorm (fun p : ℝ × Plane =>
        BoundedEulerFlow.field (w₀ n) R (X n) p.1 p.2 - u p.1 p.2) 2 (localMeasure r)).toReal)
        atTop (𝓝 0) := by
  have hpaths (n : ℕ) := BoundedEulerTransport.strongLocalL2Path_field
    (h1 n) (hTop n) (hs n) (hX n) r hr
  have hj (n : ℕ) : AEStronglyMeasurable
      (Function.uncurry (BoundedEulerFlow.field (w₀ n) R (X n))) (localMeasure r) := by
    have hm := BoundedEulerTransport.velocity_measurable (h1 n) (hTop n) (hs n) (hX n)
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hm
    exact hm.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact spacetime_convergence_of_uniform hpaths (hu r hr) hj hum.aestronglyMeasurable hconv

/-- Actual finite Euler data supply EVERY analytic convergence input; the
same extracted index is retained before all branches and all real balls. -/
theorem exists_common_spacetime_limit {B : Type*} [Countable B] {q M R : ℝ} (hq : 3 ≤ q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ b n x = 0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal +
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ u : B → ℝ → Plane → Plane, (∀ b, StronglyMeasurable (Function.uncurry (u b))) ∧
      ∃ hu : ∀ b, StrongLocalL2Path (u b), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ b (r : ℝ) (hr : 0 < r), TendstoUniformly
          (fun n t => fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n)) (hX b (φ n)) r hr t)
          (fun t : Time => ((hu b r hr).memLp t t.2).toLp (u b t)) atTop) ∧
        ∀ b (r : ℝ) (_hr : 0 < r),
          (∀ n, MemLp (Function.uncurry (BoundedEulerFlow.field (w₀ b (φ n)) R (X b (φ n))))
            2 (localMeasure r)) ∧ MemLp (Function.uncurry (u b)) 2 (localMeasure r) ∧
          Tendsto (fun n => (eLpNorm (fun p : ℝ × Plane =>
            BoundedEulerFlow.field (w₀ b (φ n)) R (X b (φ n)) p.1 p.2 - u b p.1 p.2)
              2 (localMeasure r)).toReal) atTop (𝓝 0) := by
  obtain ⟨u, hum, hu, φ, hφ, hconv⟩ := RepresentedClosedTimeLimit.exists_common_strong_path
    hq w₀ h1 hTop hs X hX hM
  refine ⟨u, hum, hu, φ, hφ, hconv, ?_⟩
  intro b r hr
  exact constructed_spacetime_convergence (fun n => h1 b (φ n)) (fun n => hTop b (φ n))
    (fun n => hs b (φ n)) (fun n => hX b (φ n)) (hu b) (hum b) hr (hconv b r hr)

end EulerLean.Euler.LocalSpacetimeVelocityConvergence
