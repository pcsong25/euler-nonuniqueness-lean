import EulerLean.Euler.BackwardFlowConvergence
import EulerLean.Euler.BackwardRegularFlow
import EulerLean.Euler.Compactness

/-!
# Genuine uniform convergence of the original inverse maps

Source PDF65-66, (6.8). The actual bounded-speed forward RLFs construct their
backward RLFs from the SAME maps and actual per-time inverses. The proved
logarithmic/Markov theorem then gives one index before every terminal time.
Per-time endpoint a.e. equality transfers the measures to the ORIGINAL inverses.
No backward-family existence, inverse-convergence or raw log-cost premise remains.

The unit-interval theorem returns the LITERAL UniformLocalInverseConvergence
predicate. It derives velocity L-infinity slices from actual joint measurability
and the genuine spacetime speed bound before applying the Sobolev estimate.
True joint weak-Jacobian Lq regularity, its uniform time-L1 norm, and genuine
local drift L1 convergence are analytic inputs exactly of the flow-stability
kind. Only LOCAL error integrability is used, on the actual common tube.

Actual forward RLFs remain inputs, including the limiting drift's RLF. This
module does not construct that rough limiting flow or claim the full existence
part of Lemma6.4. No global velocity L2 or uniform vorticity L-infinity bound is
introduced. Null sets may depend on terminal time; convergence's index does not.
-/

noncomputable section
namespace EulerLean.Euler.InverseFlowConvergence
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

/-- True original forward RLFs supply the actual backward families, and their
endpoints are the SAME original inverse maps. No backward-flow hypothesis remains. -/
theorem uniform_measure_small {T U R K : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    {un : ℕ → ℝ → Plane → Plane} {v : ℝ → Plane → Plane}
    {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane}
    {Xn Yn : ℕ → ℝ → Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hfn : ∀ n, Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    (hf : Flow.IsInvertibleRegularLagrangianFlowOn T v X Y)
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
    (hspeedn : ∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖un n z.1 z.2‖ ≤ U)
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖v z.1 z.2‖ ≤ U)
    (hlocal : ∀ n, Integrable (fun z : ℝ × Plane ↦ ‖un n z.1 z.2 - v z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0 : Plane) (R+U*T)))))
    (herror : Tendsto (fun n ↦ BackwardFlowConvergence.localError T (R+U*T) (un n) v) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 T,
      volume.restrict (ball (0 : Plane) R) {z | ε < ‖Yn n τ z - Y τ z‖} < ENNReal.ofReal η := by
  have hback (n : ℕ) (τ : ℝ) (hτ : τ ∈ Icc 0 T) :=
    And.intro (BackwardRegularFlow.regularFlow hT hU (hfn n) (hspeedn n) hτ)
      (BackwardRegularFlow.regularFlow hT hU hf hspeed hτ)
  have hb := BackwardFlowConvergence.uniform_measure_small hU hback hp hq hum hJm hweak hup hJq
    hJNI hJB hspeed hlocal herror
  intro ε hε η hη
  filter_upwards [hb ε hε η hη] with n hn τ hτ
  have he : {z | ε < ‖BackwardRegularFlow.backward (Xn n) (Yn n) τ τ z -
      BackwardRegularFlow.backward X Y τ τ z‖} =ᵐ[volume.restrict (ball (0 : Plane) R)]
      {z | ε < ‖Yn n τ z - Y τ z‖} := by
    filter_upwards [(BackwardRegularFlow.endpoint_eq_inverse (hfn n) hτ).filter_mono
        (ae_mono Measure.restrict_le_self),
      (BackwardRegularFlow.endpoint_eq_inverse hf hτ).filter_mono
        (ae_mono Measure.restrict_le_self)] with z hzn hz
    apply propext
    change (ε < ‖BackwardRegularFlow.backward (Xn n) (Yn n) τ τ z -
      BackwardRegularFlow.backward X Y τ τ z‖) ↔ (ε < ‖Yn n τ z - Y τ z‖)
    rw [hzn, hz]
  rw [← measure_congr he]
  exact hn τ hτ

/-- The literal source predicate (6.8), from actual forward RLFs and genuine
local drift convergence on EVERY ball. Rough limit-flow existence is still an input. -/
theorem uniformLocalInverseConvergence {U K : ℝ} (hU : 0 ≤ U)
    {un : ℕ → ℝ → Plane → Plane} {v : ℝ → Plane → Plane}
    {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane}
    {Xn Yn : ℕ → ℝ → Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hfn : ∀ n, Flow.IsInvertibleRegularLagrangianFlow (un n) (Xn n) (Yn n))
    (hf : Flow.IsInvertibleRegularLagrangianFlow v X Y)
    {q : ℝ} (hq : 1 < q)
    (hum : ∀ n, AEStronglyMeasurable (Function.uncurry (un n))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hJm : ∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hweak : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t))
    (hJq : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hJNI : ∀ n, Integrable (fun t ↦ (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hJB : ∀ n, (∫ t in Icc 0 1, (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K)
    (hspeedn : ∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume), ‖un n z.1 z.2‖ ≤ U)
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume), ‖v z.1 z.2‖ ≤ U)
    (hlocal : ∀ S > 0, ∀ n, Integrable (fun z : ℝ × Plane ↦ ‖un n z.1 z.2 - v z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume.restrict (ball (0 : Plane) S))))
    (herror : ∀ S > 0, Tendsto (fun n ↦ BackwardFlowConvergence.localError 1 S (un n) v) atTop (𝓝 0)) :
    Compactness.UniformLocalInverseConvergence Yn Y := by
  have hup (n : ℕ) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      MemLp (un n t) ⊤ volume := by
    filter_upwards [(hum n).prodMk_left, ae_ae_of_ae_prod (hspeedn n)] with t hm hb
    exact memLp_top_of_bound hm U hb
  intro R hR ε hε η hη
  have hS : 0 < R+U*1 := by linarith
  have hb := uniform_measure_small zero_le_one hU (fun n ↦ (hfn n).on_unit) hf.on_unit le_top hq
    hum hJm hweak hup hJq hJNI hJB hspeedn hspeed (hlocal (R+U*1) hS) (herror (R+U*1) hS)
  filter_upwards [hb ε hε η hη] with n hn t ht
  have hm : MeasurableSet {z | ε < ‖Yn n t z - Y t z‖} :=
    measurableSet_lt measurable_const (((hfn n).inverse_at t ht).measurable_inverse.sub
      (hf.inverse_at t ht).measurable_inverse).norm
  simpa only [Measure.restrict_apply hm, inter_comm, Set.ofPred_and, Set.ofPred_mem_eq] using hn t ht

end EulerLean.Euler.InverseFlowConvergence
