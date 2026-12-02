import EulerLean.Euler.LocalSpacetimeVelocityConvergence
import EulerLean.Euler.BackwardFlowConvergence

/-!
# Actual local drift L1 costs from the same spacetime L2 limit

Source PDF65-66. On each finite observation ball the genuine product-L2
memberships and convergence already proved for the actual selected fields
imply actual L1 membership and convergence by primary Holder comparison.
The open-time and closed-time product measures are proved EQUAL before
any measurability, membership or Fubini use. Genuine norm integrability
precedes identification of the iterated localError cost with the real L1
seminorm; the latter is finite before all comparisons and limits.

The actual-family wrapper preserves the SAME chosen joint representative
and uniform-time class convergence, with no additional field bound,
spacetime convergence, drift integrability or error-convergence oracle.
It does not construct a limiting flow, MP map, inverse or trajectory ODE.
-/

noncomputable section
namespace EulerLean.Euler.LocalDriftL1Convergence
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Closed-time measure used by the actual flow cost, not a definitionally
identified replacement of the open-time spacetime measure. -/
def closedLocalMeasure (S : ℝ) : Measure (ℝ × Plane) :=
  ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod
    (volume.restrict (Metric.ball (0 : Plane) S))

theorem localMeasure_eq_closed (S : ℝ) :
    LocalSpacetimeVelocityConvergence.localMeasure S = closedLocalMeasure S := by
  simp only [LocalSpacetimeVelocityConvergence.localMeasure, closedLocalMeasure,
    BoundedEulerTimeAverages.timeMeasure, restrict_Ioo_eq_restrict_Icc]

instance finite_closedLocalMeasure (S : ℝ) : IsFiniteMeasure (closedLocalMeasure S) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have : IsFiniteMeasure ((volume : Measure Plane).restrict (Metric.ball (0 : Plane) S)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  unfold closedLocalMeasure
  infer_instance

/-- The raw Holder bound is finite before passage to the real L1 norm. -/
theorem norm_one_le_two {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 2 μ) :
    MemLp f 1 μ ∧ (eLpNorm f 1 μ).toReal ≤
      (μ univ).toReal ^ (1 / 2 : ℝ) * (eLpNorm f 2 μ).toReal := by
  have hraw : eLpNorm f 1 μ ≤ eLpNorm f 2 μ * (μ univ) ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf.aestronglyMeasurable using 1
    norm_num
  have hfinite : eLpNorm f 2 μ * (μ univ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
  refine ⟨hf.mono_exponent (by norm_num), ?_⟩
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] using
    ENNReal.toReal_mono hfinite hraw

/-- Genuine local spacetime L2 convergence supplies actual drift-norm L1
and the exact iterated cost converging to zero. Open/closed endpoint measure
equality is proved BEFORE membership, measurability and Fubini are used. -/
theorem localError_tendsto {f : ℕ → ℝ → Plane → Plane} {g : ℝ → Plane → Plane} {S : ℝ}
    (hf : ∀ n, MemLp (Function.uncurry (f n)) 2 (LocalSpacetimeVelocityConvergence.localMeasure S))
    (hg : MemLp (Function.uncurry g) 2 (LocalSpacetimeVelocityConvergence.localMeasure S))
    (hconv : Tendsto (fun n => (eLpNorm (fun z : ℝ × Plane => f n z.1 z.2 - g z.1 z.2)
      2 (LocalSpacetimeVelocityConvergence.localMeasure S)).toReal) atTop (𝓝 0)) :
    (∀ n, Integrable (fun z : ℝ × Plane => ‖f n z.1 z.2 - g z.1 z.2‖) (closedLocalMeasure S)) ∧
      Tendsto (fun n => BackwardFlowConvergence.localError 1 S (f n) g) atTop (𝓝 0) := by
  rw [localMeasure_eq_closed] at hf hg hconv
  have hdiff (n : ℕ) : MemLp (fun z : ℝ × Plane => f n z.1 z.2 - g z.1 z.2) 2 (closedLocalMeasure S) :=
    (hf n).sub hg
  have hnorm (n : ℕ) := norm_one_le_two (hdiff n)
  have hi (n : ℕ) : Integrable (fun z : ℝ × Plane => ‖f n z.1 z.2 - g z.1 z.2‖)
      (closedLocalMeasure S) := (memLp_one_iff_integrable.mp (hnorm n).1).norm
  have heq (n : ℕ) : BackwardFlowConvergence.localError 1 S (f n) g =
      (eLpNorm (fun z : ℝ × Plane => f n z.1 z.2 - g z.1 z.2) 1 (closedLocalMeasure S)).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (hdiff n).aestronglyMeasurable]
    exact (integral_prod _ (hi n)).symm
  refine ⟨hi, ?_⟩
  simp_rw [heq]
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => (hnorm n).2)
    (by simpa only [mul_zero] using hconv.const_mul ((closedLocalMeasure S univ).toReal ^ (1 / 2 : ℝ)))

/-- Application to the SAME actual constructed field sequence and SAME
already selected joint velocity representative/time-uniform class limit. -/
theorem constructed_localError_tendsto {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    {R : ℝ} (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hconv : ∀ (S : ℝ) (hS : 0 < S), TendstoUniformly
      (fun n t => CanonicalLocalTimeCompactness.fieldClass (h1 n) (hTop n) (hs n) (hX n) S hS t)
      (fun t : CanonicalLocalTimeCompactness.Time => ((hu S hS).memLp t t.2).toLp (u t)) atTop)
    {S : ℝ} (hS : 0 < S) :
    (∀ n, Integrable (fun z : ℝ × Plane => ‖BoundedEulerFlow.field (w₀ n) R (X n) z.1 z.2 - u z.1 z.2‖)
      (closedLocalMeasure S)) ∧
      Tendsto (fun n => BackwardFlowConvergence.localError 1 S
        (BoundedEulerFlow.field (w₀ n) R (X n)) u) atTop (𝓝 0) := by
  have h := LocalSpacetimeVelocityConvergence.constructed_spacetime_convergence
    h1 hTop hs hX hu hum hS (hconv S hS)
  exact localError_tendsto h.1 h.2.1 h.2.2

end EulerLean.Euler.LocalDriftL1Convergence
