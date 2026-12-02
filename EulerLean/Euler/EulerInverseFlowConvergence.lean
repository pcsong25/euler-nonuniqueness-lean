import EulerLean.Euler.InverseFlowConvergence
import EulerLean.Euler.Definition

/-!
# Actual Euler inverse maps satisfy the proved logarithmic stability criterion

The original Euler evolutions themselves supply the real RLFs, per-time
inverses and genuine joint velocity measurability. Endpoint nullity transfers
that measurability from the open physical slab to the closed slab before any
Fubini argument. The actual backwards are constructed from these SAME original
maps; no canonical-map substitution or backward-flow hypothesis is made here.

Genuine weak-Jacobian Lq/time-L1 bounds, common actual spacetime speed, and
local drift L1 convergence give the LITERAL terminal-uniform inverse-convergence
predicate through the proved analytic theorem. These are explicit analytic
stability hypotheses, not a replacement for the still-required limit Euler/rough
flow construction. No raw logarithmic bound, vorticity infinity bound, global
velocity L2, global drift-error L1 or inverse convergence is assumed.
-/

noncomputable section
namespace EulerLean.Euler.EulerInverseFlowConvergence
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem velocity_aestronglyMeasurable_closed {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution p hp w₀) :
    AEStronglyMeasurable (Function.uncurry e.velocity)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume) := by
  have hm := e.velocity_measurable
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hm
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hm

/-- Actual Euler flows and inverse maps are used directly. All backward maps,
path costs and log bounds are derived; only the actual Sobolev/drift hypotheses remain. -/
theorem uniformLocalInverseConvergence {p : ℝ} {hp : 1 < p}
    {w₀n : ℕ → Plane → ℝ} {w₀ : Plane → ℝ}
    (en : ∀ n, LagrangianEulerEvolution p hp (w₀n n)) (e : LagrangianEulerEvolution p hp w₀)
    {U K : ℝ} (hU : 0 ≤ U) {q : ℝ} (hq : 1 < q)
    {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane}
    (hJm : ∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hweak : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian ((en n).velocity t) (Jn n t))
    (hJq : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hJNI : ∀ n, Integrable (fun t ↦ (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hJB : ∀ n, (∫ t in Icc 0 1, (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K)
    (hspeedn : ∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖(en n).velocity z.1 z.2‖ ≤ U)
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume), ‖e.velocity z.1 z.2‖ ≤ U)
    (hlocal : ∀ S > 0, ∀ n, Integrable (fun z : ℝ × Plane ↦ ‖(en n).velocity z.1 z.2-e.velocity z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume.restrict (ball (0 : Plane) S))))
    (herror : ∀ S > 0, Tendsto (fun n ↦ BackwardFlowConvergence.localError 1 S (en n).velocity e.velocity)
      atTop (𝓝 0)) :
    Compactness.UniformLocalInverseConvergence (fun n ↦ (en n).inverseFlow) e.inverseFlow :=
  InverseFlowConvergence.uniformLocalInverseConvergence hU
    (fun n ↦ (en n).regularLagrangianFlow) e.regularLagrangianFlow hq
    (fun n ↦ velocity_aestronglyMeasurable_closed (en n))
    hJm hweak hJq hJNI hJB hspeedn hspeed hlocal herror

end EulerLean.Euler.EulerInverseFlowConvergence
