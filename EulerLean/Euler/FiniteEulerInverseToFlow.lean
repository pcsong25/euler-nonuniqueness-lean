import EulerLean.Euler.FiniteEulerFlowCauchy
import EulerLean.Euler.InverseFlowConvergence

/-! Original finite inverse maps converge to ANY actual SAME-u RLF inverse.
The actual finite family and the SAME strong local velocity limit derive every
Jacobian, common finite-q cost and local drift-error premise internally. Only
an actual limiting RLF and its honest doubled canonical speed bound are added;
the raw canonical preflow constructor supplies both before transport. No complete
limiting Euler evolution or inverse convergence/continuity is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.FiniteEulerInverseToFlow
open Set Filter MeasureTheory BoundedEulerSupport CanonicalLocalTimeCompactness
open scoped ENNReal Topology

theorem uniform_inverse_convergence {q M R : ℝ} (hq : 3 ≤ q)
    {w₀ : ℕ → Plane → ℝ}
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
      (fun t : Time => ((hu S hS).memLp t t.2).toLp (u t)) atTop)
    {F Y : ℝ → Plane → Plane} (hFlow : Flow.IsInvertibleRegularLagrangianFlow u F Y)
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ 2 * lqSpeed q M) :
    Compactness.UniformLocalInverseConvergence
      (fun n => BoundedEulerFlow.inverse (w₀ n) R (X n)) Y := by
  obtain ⟨J, hJm, hfm, hJ, hJI, hJB⟩ :=
    FiniteEulerWeakJacobian.exists_family hq h1 hTop hs hX hM
  have hU₀ : 0 ≤ lqSpeed q M := FiniteEulerFlowCauchy.speed_nonneg hM
  have hU : 0 ≤ 2 * lqSpeed q M := mul_nonneg (by norm_num) hU₀
  have hfn (n : ℕ) : Flow.IsInvertibleRegularLagrangianFlow
      (BoundedEulerFlow.field (w₀ n) R (X n))
      (BoundedEulerFlow.forward (w₀ n) R (X n))
      (BoundedEulerFlow.inverse (w₀ n) R (X n)) :=
    (BoundedEulerFlow.flow_properties (h1 n) (hTop n) (hs n) (hX n)).regularFlow
  have hweak (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      CanonicalWeakGradient.IsWeakJacobian (BoundedEulerFlow.field (w₀ n) R (X n) t) (J n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).1
  have hJq (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      MemLp (J n t) (ENNReal.ofReal q) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).2.1
  have hspeedn (n : ℕ) : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖BoundedEulerFlow.field (w₀ n) R (X n) z.1 z.2‖ ≤ 2 * lqSpeed q M :=
    (FiniteEulerFlowCauchy.closed_speed hq h1 hTop hs hX hM n).mono
      (fun _ hz => hz.trans (by linarith))
  have hD (S : ℝ) (hS : 0 < S) :=
    LocalDriftL1Convergence.constructed_localError_tendsto h1 hTop hs hX hu hum hconv hS
  exact InverseFlowConvergence.uniformLocalInverseConvergence hU hfn hFlow
    (by linarith) hfm (fun n => (hJm n).aestronglyMeasurable) hweak hJq hJI hJB
    hspeedn hspeed (fun S hS => (hD S hS).1) (fun S hS => (hD S hS).2)

end EulerLean.Euler.FiniteEulerInverseToFlow
