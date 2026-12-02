import EulerLean.Euler.FiniteEulerInverseCompactness
import EulerLean.Euler.MeasurePreservingBoundedLimit

/-!
# Actual every-time measure preservation of the inverse compactness limit

Source PDF65-66. At EACH fixed physical time, actual whole-sequence local
L1 class convergence on all integer balls gives a genuine GLOBAL spatial
AE subsequence by the audited expanding-ball extraction. The original
approximate inverse maps preserve measure and have a genuine common
finite-q displacement bound. The proved compact-test bounded-displacement
limit theorem therefore gives measure preservation of the SAME selected
joint inverse representative at EVERY closed physical time.

The extraction may depend on the fixed time; no common all-time spatial
AE inverse convergence is asserted. The final wrapper constructs the
actual joint representative and continuous local L1 classes from the SAME
finite Euler family and SAME chosen velocity limit, retaining WHOLE-
sequence uniform-time convergence. No limiting flow, inverse identity,
trajectory AC or inverse temporal Lipschitz property is an input or a
conclusion. Finite-q estimates determine the common displacement; no
uniform vorticity-infinity norm is used.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerInverseMeasurePreserving
open Set Filter MeasureTheory CanonicalLocalTimeCompactness LocalL1Completion
open scoped ENNReal Topology

/-- Every physical inverse slice preserves measure. A genuine GLOBAL AE
subsequence is derived separately at each time from the actual local L1
limits; no common all-time AE pointwise inverse convergence is asserted. -/
theorem measurePreserving_slices {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal +
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M)
    {Y : ℝ → Plane → Plane} (hYm : StronglyMeasurable (Function.uncurry Y))
    (hY : ∀ r : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (Metric.ball (0 : Plane) r)))
    (hn : ∀ (r : ℝ) (n : ℕ) (t : Time),
      MemLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) 1 (volume.restrict (Metric.ball (0 : Plane) r)))
    (hconv : ∀ r : ℝ, TendstoUniformly
      (fun n (t : Time) => (hn r n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t))
      (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop) :
    ∀ t : Time, MeasurePreserving (Y t) volume volume := by
  intro t
  obtain ⟨φ, _hφ, hφlim⟩ := LocalL1Completion.exists_subsequence
    (fun k n => hn ((k : ℝ) + 1) n t)
    (fun k => (hY ((k : ℝ) + 1)).memLp t t.2)
    (fun k => (hconv ((k : ℝ) + 1)).tendsto_at t)
  have hm : Measurable (Y t) :=
    (hYm.comp_measurable (measurable_const.prodMk measurable_id)).measurable
  have hMP (n : ℕ) :=
    ((BoundedEulerFlow.flow_properties (h1 (φ n)) (hTop (φ n)) (hs (φ n)) (hX (φ n))).regularFlow.inverse_at t t.2).inverse_measurePreserving
  have hb (n : ℕ) := BoundedEulerSupport.inverse_displacement_of_initial_lq_bound
    (h1 (φ n)) (hTop (φ n)) (hs (φ n)) (hX (φ n)) (by linarith : 2 < q) (hM (φ n)) t t.2
  exact MeasurePreservingBoundedLimit.measurePreserving (FiniteEulerFlowCauchy.speed_nonneg hM)
    hm hMP hb hφlim

/-- The actual finite Euler family supplies the SAME jointly measurable
whole-sequence inverse limit and EVERY-time MP, without a limit-flow or
inverse-identity premise. -/
theorem exists_joint_inverse {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal +
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M)
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hconv : ∀ (S : ℝ) (hS : 0 < S), TendstoUniformly
      (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) S hS t)
      (fun t : Time => ((hu S hS).memLp t t.2).toLp (u t)) atTop) :
    ∃ Y : ℝ → Plane → Plane, StronglyMeasurable (Function.uncurry Y) ∧
      (∀ t : Time, MeasurePreserving (Y t) volume volume) ∧
      ∃ hY : ∀ r : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (Metric.ball (0 : Plane) r)),
        ∃ hn : ∀ (r : ℝ) (n : ℕ) (t : Time),
          MemLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) 1 (volume.restrict (Metric.ball (0 : Plane) r)),
          ∀ r : ℝ, TendstoUniformly
            (fun n (t : Time) => (hn r n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t))
            (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop := by
  obtain ⟨Y, hYm, hY, hn, hc⟩ := FiniteEulerInverseCompactness.exists_joint_inverse hq h1 hTop hs hX hM hu hum hconv
  exact ⟨Y, hYm, measurePreserving_slices hq h1 hTop hs hX hM hYm hY hn hc, hY, hn, hc⟩

end EulerLean.Euler.FiniteEulerInverseMeasurePreserving
