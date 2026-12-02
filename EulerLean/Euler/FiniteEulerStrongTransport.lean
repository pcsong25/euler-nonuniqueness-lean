import EulerLean.Euler.FiniteEulerInverseMeasurePreserving
import EulerLean.Euler.InverseLocalL1Criteria
import EulerLean.Euler.TransportConvergence

/-!
# Actual strong transported-vorticity limit without a limiting flow premise

Source PDF66-67, the inverse compactness-to-transport passage. The ORIGINAL
finite Euler inverse classes have proved whole-sequence uniform local L1
convergence. Primary raw Markov derives genuine uniform local convergence
in measure; actual global AE extraction at each fixed time passes the
common displacement bound. Actual inverse MP and exact finite vorticity
representation discharge all inputs of the previously audited simultaneous
smooth-approximation transport theorem.

The SAME representative nu composed with the SAME selected joint inverse Y
therefore has actual strong continuous L1 and Lq paths and uniform strong
convergence of the original finite vorticities. The construction wrapper
chooses Y ONCE and retains every-time MP, continuous local inverse classes
and their whole-sequence convergence. No limiting RLF/ODE, inverse identity,
transport convergence or inverse temporal Lipschitz bound is supplied.

Strong initial L1/Lq convergence is the explicit source analytic criterion;
its application to the manuscript cutoff data remains separate. Exact
transport through the forward limit still requires the true inverse laws,
and the limiting Euler evolution requires the limiting ODE and assembly.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerStrongTransport
open Set Filter MeasureTheory BoundedEulerSupport CanonicalLocalTimeCompactness Compactness
open scoped ENNReal Topology

theorem one_lt_of_three_le {q : ℝ} (hq : 3≤q) : 1<q := by linarith

section Family
variable {q M R : ℝ} (hq : 3≤q) {w₀ : ℕ → Plane → ℝ}
  (h1 : ∀ n,MemLp (w₀ n) 1 volume) (hTop : ∀ n,MemLp (w₀ n) ⊤ volume)
  (hs : ∀ n x,x∉Metric.closedBall (0:Plane) R → w₀ n x=0)
  {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane)}
  (hX : ∀ n k,RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
  (hM : ∀ n,(eLpNorm (w₀ n) 1 volume).toReal+
    (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal≤M)
  {Y : ℝ → Plane → Plane} (hYm : StronglyMeasurable (Function.uncurry Y))
  (hYMP : ∀ t:Time,MeasurePreserving (Y t) volume volume)
  (hY : ∀ r:ℝ,StrongLpPath Y 1 le_rfl (volume.restrict (Metric.ball (0:Plane) r)))
  (hn : ∀ r n (t:Time),MemLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) 1
    (volume.restrict (Metric.ball (0:Plane) r)))
  (hc : ∀ r,TendstoUniformly
    (fun n (t:Time) => (hn r n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t))
    (fun t:Time => ((hY r).memLp t t.2).toLp (Y t)) atTop)

include h1 hTop hs hX hYm hY hn hc in
theorem inverse_uniform_measure : UniformLocalInverseConvergence
    (fun n => BoundedEulerFlow.inverse (w₀ n) R (X n)) Y := by
  have hm (n:ℕ) (t:Time) : Measurable (BoundedEulerFlow.inverse (w₀ n) R (X n) t) :=
    ((FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX n).inverse_at t t.2).measurable_inverse
  have hgm (t:Time) : Measurable (Y t) :=
    (hYm.comp_measurable (measurable_const.prodMk measurable_id)).measurable
  exact InverseLocalL1Criteria.uniform_local_measure hm hgm hn
    (fun r t => (hY r).memLp t t.2) hc

include hq h1 hTop hs hX hM hY hn hc in
theorem inverse_displacement : ∀ t∈Icc (0:ℝ) 1,∀ᵐ x ∂volume,‖Y t x-x‖≤lqSpeed q M := by
  intro t ht
  exact InverseLocalL1Criteria.displacement_of_local_limits
    (fun k n => hn ((k:ℝ)+1) n ⟨t,ht⟩)
    (fun k => (hY ((k:ℝ)+1)).memLp t ht)
    (fun k => (hc ((k:ℝ)+1)).tendsto_at ⟨t,ht⟩)
    (fun n => inverse_displacement_of_initial_lq_bound
      (h1 n) (hTop n) (hs n) (hX n) (by linarith : 2<q) (hM n) t ht)

include hq h1 hTop hs hX hM hYm hYMP hY hn hc in
theorem strong_transport {ν : Plane → ℝ}
    (hInit1 : InitialLpConvergence w₀ ν 1 le_rfl)
    (hInitq : InitialLpConvergence w₀ ν (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_of_three_le hq))) :
    UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
      (fun t => ν ∘ Y t) 1 le_rfl volume ∧
    UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
      (fun t => ν ∘ Y t) (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) volume := by
  have hF : ∀ n t,t∈Icc (0:ℝ) 1 →
      MeasurePreserving (BoundedEulerFlow.inverse (w₀ n) R (X n) t) volume volume := by
    intro n t ht
    exact ((FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX n).inverse_at t ht).inverse_measurePreserving
  have hG : ∀ t,t∈Icc (0:ℝ) 1 → MeasurePreserving (Y t) volume volume :=
    fun t ht => hYMP ⟨t,ht⟩
  have hcar := hInit1.ae_zero_outside_of_common_support Metric.isClosed_closedBall.measurableSet
    (fun n => Eventually.of_forall (hs n))
  have hcarOpen : ∀ᵐ x ∂(volume:Measure Plane), x∉Metric.ball (0:Plane) (max R 0+1) → ν x=0 := by
    filter_upwards [hcar] with x hx hxo
    apply hx
    exact fun hxc => hxo (Metric.closedBall_subset_ball (by linarith [le_max_left R 0]) hxc)
  exact uniformStrongLp_one_and_q_of_inverse_compositions (one_lt_of_three_le hq) hInit1 hInitq
    (inverse_uniform_measure h1 hTop hs hX hYm hY hn hc) hF hG
    (FiniteEulerFlowCauchy.speed_nonneg hM) (by positivity : 0<max R 0+1)
    (fun n => inverse_displacement_of_initial_lq_bound
      (h1 n) (hTop n) (hs n) (hX n) (by linarith : 2<q) (hM n))
    (inverse_displacement hq h1 hTop hs hX hM hY hn hc) hcarOpen
    (fun n t _ => Eventually.of_forall fun _ => rfl)
    (fun n => BoundedEulerTransport.strongLp (h1 n) (hTop n) (hs n) (hX n) 1 (by simp) (by simp))
    (fun n => BoundedEulerTransport.strongLp (h1 n) (hTop n) (hs n) (hX n)
      (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) ENNReal.ofReal_ne_top)

end Family
theorem exists_strong_transport {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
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
    {ν : Plane → ℝ} (hInit1 : InitialLpConvergence w₀ ν 1 le_rfl)
    (hInitq : InitialLpConvergence w₀ ν (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_of_three_le hq))) :
    ∃ Y : ℝ → Plane → Plane, StronglyMeasurable (Function.uncurry Y) ∧
      (∀ t : Time, MeasurePreserving (Y t) volume volume) ∧
      ∃ hY : ∀ r : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (Metric.ball (0 : Plane) r)),
        ∃ hn : ∀ (r : ℝ) (n : ℕ) (t : Time),
          MemLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) 1 (volume.restrict (Metric.ball (0 : Plane) r)),
          (∀ r : ℝ, TendstoUniformly
            (fun n (t : Time) => (hn r n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t))
            (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop) ∧
          UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
            (fun t => ν ∘ Y t) 1 le_rfl volume ∧
          UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
            (fun t => ν ∘ Y t) (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) volume := by
  obtain ⟨Y,hYm,hYMP,hY,hn,hc⟩ := FiniteEulerInverseMeasurePreserving.exists_joint_inverse
    hq h1 hTop hs hX hM hu hum hconv
  exact ⟨Y,hYm,hYMP,hY,hn,hc,strong_transport hq h1 hTop hs hX hM hYm hYMP hY hn hc hInit1 hInitq⟩

end EulerLean.Euler.FiniteEulerStrongTransport
