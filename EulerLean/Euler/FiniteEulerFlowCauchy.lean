import EulerLean.Euler.FiniteEulerWeakJacobian
import EulerLean.Euler.LocalDriftL1Convergence
import EulerLean.Euler.FlowLocalL1Limit

/-!
# Actual finite Euler flow Cauchy control and local L1 path limits

Source PDF65-66. The SAME actual finite canonical Euler fields supply their
actual forward/inverse RLF maps, genuine joint weak Jacobians with the
common finite-q time cost, and the canonical speed bound depending only
on the initial L1+Lq bound. Actual local strong spacetime L2 convergence of
the already selected velocity representative gives the genuine LOCAL
closed-time drift L1 costs and their convergence.

Thus every analytic premise of the proved logarithmic flow estimate is
discharged. ONE index controls both actual forward and inverse map families,
both map indices, and ALL physical times on each finite observation ball.
No limiting flow, assigned Jacobian, speed/modulus/cost estimate, inverse
regularity or Cauchy-in-measure premise is supplied.

The actual complete-space theorem also constructs a WHOLE-sequence local
L1 forward class-path limit and derives its common temporal Lipschitz bound.
Only the forward maps receive that bound. Global realization/gluing, MP,
inverse identities and the limiting trajectory ODE remain separate. No
limiting RLF or full manuscript compactness assertion is made here.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerFlowCauchy
open Set Filter MeasureTheory BoundedEulerSupport
open scoped ENNReal Topology

section Family
variable {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
  (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
  (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
  {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
  (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
  (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal +
    (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M)
  {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
  (hum : StronglyMeasurable (Function.uncurry u))
  (hconv : ∀ (S : ℝ) (hS : 0 < S), TendstoUniformly
    (fun n t => CanonicalLocalTimeCompactness.fieldClass (h1 n) (hTop n) (hs n) (hX n) S hS t)
    (fun t : CanonicalLocalTimeCompactness.Time => ((hu S hS).memLp t t.2).toLp (u t)) atTop)

include h1 hTop hs hX in
theorem regularFlow (n : ℕ) : Flow.IsInvertibleRegularLagrangianFlowOn 1
    (BoundedEulerFlow.field (w₀ n) R (X n))
    (BoundedEulerFlow.forward (w₀ n) R (X n))
    (BoundedEulerFlow.inverse (w₀ n) R (X n)) :=
  (BoundedEulerFlow.flow_properties (h1 n) (hTop n) (hs n) (hX n)).regularFlow.on_unit

include hM in
theorem speed_nonneg : 0 ≤ lqSpeed q M :=
  lqSpeed_nonneg q ((add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (hM 0))

include h1 hTop hs hX hq hM in
theorem closed_speed (n : ℕ) :
    ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod volume),
      ‖BoundedEulerFlow.field (w₀ n) R (X n) z.1 z.2‖ ≤ lqSpeed q M := by
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane)))]
    with z hz
  exact field_speed_of_initial_lq_bound (h1 n) (hTop n) (hs n) (hX n) (by linarith) (hM n) z.1 hz.1 z.2

include h1 hTop hs hX hq hM hu hum hconv in
/-- Every Jacobian, speed and drift-cost premise is derived from the actual
finite fields and the SAME chosen strong local velocity limit. No limiting
flow, path regularity, common-J oracle or map Cauchy premise is supplied. -/
theorem uniform_cauchy {r : ℝ} (hr : 0 < r) :
    ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1,
      volume.restrict (Metric.ball (0 : Plane) r)
        {x | ε < ‖BoundedEulerFlow.forward (w₀ n) R (X n) t x -
          BoundedEulerFlow.forward (w₀ m) R (X m) t x‖} < ENNReal.ofReal η ∧
      volume.restrict (Metric.ball (0 : Plane) r)
        {x | ε < ‖BoundedEulerFlow.inverse (w₀ n) R (X n) t x -
          BoundedEulerFlow.inverse (w₀ m) R (X m) t x‖} < ENNReal.ofReal η := by
  obtain ⟨J, hJm, hfm, hJ, hJI, hJB⟩ := FiniteEulerWeakJacobian.exists_family hq h1 hTop hs hX hM
  have hU := speed_nonneg hM
  have hd := LocalDriftL1Convergence.constructed_localError_tendsto h1 hTop hs hX hu hum hconv
    (S := r + lqSpeed q M * 1) (by positivity)
  have hweak (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      CanonicalWeakGradient.IsWeakJacobian (BoundedEulerFlow.field (w₀ n) R (X n) t) (J n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).1
  have hJq (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (J n t) (ENNReal.ofReal q) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).2.1
  exact FlowCauchyInMeasure.uniform_cauchy_of_local_convergence
    (T := 1) (U := lqSpeed q M) (R := r) (by norm_num) hU
    (regularFlow h1 hTop hs hX) (by linarith : 1 < q) hfm
    (fun n => (hJm n).aestronglyMeasurable) hweak hJq hJI hJB
    (closed_speed hq h1 hTop hs hX hM) hd.1 hd.2

include h1 hTop hs hX hq hM hu hum hconv in
/-- Actual finite Euler forward maps have a WHOLE-sequence continuous local
L1 class-path limit, with the genuine common temporal Lipschitz bound. The
limit is not assigned MP, inverse or ODE properties here. -/
theorem exists_forward_l1_limit {r : ℝ} (hr : 0 < r) :
    ∃ hf : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1),
      MemLp (BoundedEulerFlow.forward (w₀ n) R (X n) t) 1 (volume.restrict (Metric.ball (0 : Plane) r)),
      ∃ Z : C(Icc (0 : ℝ) 1, Lp Plane 1 (volume.restrict (Metric.ball (0 : Plane) r))),
        (∀ δ > 0, ∀ᶠ n in atTop, ∀ t : Icc (0 : ℝ) 1,
          ‖(hf n t).toLp (BoundedEulerFlow.forward (w₀ n) R (X n) t) - Z t‖ < δ) ∧
        LipschitzWith (((volume (Metric.ball (0 : Plane) r)).toReal * lqSpeed q M).toNNReal) Z := by
  obtain ⟨J, hJm, hfm, hJ, hJI, hJB⟩ := FiniteEulerWeakJacobian.exists_family hq h1 hTop hs hX hM
  have hU := speed_nonneg hM
  have hd := LocalDriftL1Convergence.constructed_localError_tendsto h1 hTop hs hX hu hum hconv
    (S := r + lqSpeed q M * 1) (by positivity)
  have hweak (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      CanonicalWeakGradient.IsWeakJacobian (BoundedEulerFlow.field (w₀ n) R (X n) t) (J n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).1
  have hJq (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (J n t) (ENNReal.ofReal q) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).2.1
  exact FlowLocalL1Limit.exists_forward_limit (T := 1) (U := lqSpeed q M) (R := r)
    (by norm_num) hU hr (regularFlow h1 hTop hs hX) (by linarith : 1 < q) hfm
    (fun n => (hJm n).aestronglyMeasurable) hweak hJq hJI hJB
    (closed_speed hq h1 hTop hs hX hM) hd.1 hd.2

end Family
end EulerLean.Euler.FiniteEulerFlowCauchy
