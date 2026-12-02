import EulerLean.Euler.UniformBackwardLogEstimate
import EulerLean.Foundation.LogarithmicMarkov

/-!
# Genuine terminal-uniform convergence in measure from actual drift costs

Source PDF66, the last part of (6.8). The positive scale uses the ACTUAL
fixed-local-ball drift L1 error D_n, not a supplied logarithmic bound. Genuine
backward RLF families and original weak-Jacobian data give endpoint log L1 and
the proved terminal-uniform bound. Its genuine nonnegative real integral is
converted to the RAW ENNReal logarithmic integral before Markov is applied.

The actual uniform time-L1 Jacobian norm and D_n -> 0 give ONE index before
ALL terminal times. There is no global spatial drift-error L1 hypothesis,
no raw log-cost oracle, no uncountable null-set intersection and no bound on
vorticity infinity norms. Backward RLF existence remains explicit in this
generic component; concrete canonical backward constructors are separate.
The final limit drift's rough-flow existence is not proved by this module.
-/

noncomputable section
namespace EulerLean.Euler.BackwardFlowConvergence
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

def localError (T S : ℝ) (u v : ℝ → Plane → Plane) : ℝ :=
  ∫ t in Icc 0 T, ∫ x in ball (0 : Plane) S, ‖u t x-v t x‖

/-- The actual local drift error supplies the source scale and the proved log
estimate supplies every raw Markov premise; no logarithmic cost is assumed. -/
theorem uniform_measure_small {T U R K : ℝ} (hU : 0 ≤ U)
    {un : ℕ → ℝ → Plane → Plane} {v : ℝ → Plane → Plane}
    {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane}
    {X Xi : ℕ → ℝ → ℝ → Plane → Plane} {Y Yi : ℝ → ℝ → Plane → Plane}
    (hflows : ∀ n, ∀ τ ∈ Icc 0 T,
      Flow.IsInvertibleRegularLagrangianFlowOn τ (fun s x ↦ -un n (τ-s) x) (X n τ) (Xi n τ) ∧
      Flow.IsInvertibleRegularLagrangianFlowOn τ (fun s x ↦ -v (τ-s) x) (Y τ) (Yi τ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q)
    (hum : ∀ n, AEStronglyMeasurable (Function.uncurry (un n))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hJm : ∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hweak : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t))
    (hup : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), MemLp (un n t) p volume)
    (hJq : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hJNI : ∀ n, Integrable (fun t ↦ (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hJB : ∀ n, (∫ t in Icc 0 T, (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K)
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖v z.1 z.2‖ ≤ U)
    (hlocal : ∀ n, Integrable (fun z : ℝ × Plane ↦ ‖un n z.1 z.2 - v z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0 : Plane) (R+U*T)))))
    (herror : Tendsto (fun n ↦ localError T (R+U*T) (un n) v) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 T,
        volume.restrict (ball (0 : Plane) R) {z | ε < ‖X n τ τ z - Y τ τ z‖} < ENNReal.ofReal η := by
  let D : ℕ → ℝ := fun n ↦ localError T (R+U*T) (un n) v
  have hD (n : ℕ) : 0 ≤ D n := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  let d : ℕ → Icc (0 : ℝ) T → Plane → ℝ := fun n τ z ↦ ‖X n τ τ z - Y τ τ z‖
  have hd (n : ℕ) (τ : Icc (0 : ℝ) T) :
      AEMeasurable (d n τ) (volume.restrict (ball (0 : Plane) R)) := by
    have hf := hflows n τ τ.property
    exact (((hf.1.inverse_at τ ⟨τ.property.1, le_rfl⟩).measurePreserving.measurable.sub
      (hf.2.inverse_at τ ⟨τ.property.1, le_rfl⟩).measurePreserving.measurable).norm).aemeasurable
  have hcost (n : ℕ) (τ : Icc (0 : ℝ) T) :
      (∫⁻ z, ENNReal.ofReal (Real.log (1 + d n τ z / LogarithmicMarkov.scale D n))
        ∂volume.restrict (ball (0 : Plane) R)) ≤
      ENNReal.ofReal (64 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q * K +
        D n / LogarithmicMarkov.scale D n) := by
    have hδ := LogarithmicMarkov.scale_pos hD n
    have hb := UniformBackwardLogEstimate.integral_log_le hU hδ (hflows n) hp hq
      (hum n) (hJm n) (hweak n) (hup n) (hJq n) (hJNI n) hspeed (hlocal n) τ τ.property
    rw [← ofReal_integral_eq_lintegral_ofReal hb.1
      (Eventually.of_forall fun z ↦ Real.log_nonneg (by
        have := div_nonneg (norm_nonneg (X n τ τ z - Y τ τ z)) hδ.le
        linarith))]
    apply ENNReal.ofReal_le_ofReal
    apply hb.2.trans
    have hc : 0 ≤ 64 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q :=
      mul_nonneg (by dsimp only [FlowPathCosts.ballFactor]; positivity)
        (PlaneMaximal.normConstant_pos hq).le
    convert add_le_add_right (mul_le_mul_of_nonneg_left (hJB n) hc)
        ((LogarithmicMarkov.scale D n)⁻¹ * localError T (R+U*T) (un n) v) using 1 <;>
      dsimp only [D, localError] <;> ring
  have he := LogarithmicMarkov.uniform_measure_small_of_error hd hD herror hcost
  intro ε hε η hη
  filter_upwards [he ε hε η hη] with n hn τ ht
  exact hn ⟨τ, ht⟩

end EulerLean.Euler.BackwardFlowConvergence
