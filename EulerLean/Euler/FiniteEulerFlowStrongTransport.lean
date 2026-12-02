import EulerLean.Euler.FiniteEulerInverseToFlow
import EulerLean.Euler.FiniteEulerStrongTransport

/-! Strong transport to the SAME actual pre-transport RLF inverse.
The finite inverse comparison and simultaneous density approximation derive
actual continuous strong L1/Lq paths for the literal nu composed with Y.
All inverse convergence, both displacement bounds, MP and common support
are proved internally from the original finite family and the actual target
flow/speed. No limiting transported density or strong-vorticity path is input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.FiniteEulerFlowStrongTransport
open Set Filter MeasureTheory BoundedEulerSupport CanonicalLocalTimeCompactness
open FiniteEulerStrongTransport Compactness
open scoped ENNReal Topology

theorem strong_transport {q M R : ℝ} (hq : 3 ≤ q)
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
      ‖u z.1 z.2‖ ≤ 2 * lqSpeed q M)
    {ν : Plane → ℝ} (hInit1 : InitialLpConvergence w₀ ν 1 le_rfl)
    (hInitq : InitialLpConvergence w₀ ν (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_of_three_le hq))) :
    Compactness.UniformLocalInverseConvergence
      (fun n => BoundedEulerFlow.inverse (w₀ n) R (X n)) Y ∧
      UniformStrongLpConvergence
        (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
        (fun t => ν ∘ Y t) 1 le_rfl volume ∧
      UniformStrongLpConvergence
        (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
        (fun t => ν ∘ Y t) (ENNReal.ofReal q)
        (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) volume := by
  have hInv := FiniteEulerInverseToFlow.uniform_inverse_convergence
    hq h1 hTop hs hX hM hu hum hconv hFlow hspeed
  have hU₀ : 0 ≤ lqSpeed q M := FiniteEulerFlowCauchy.speed_nonneg hM
  have hU : 0 ≤ 2 * lqSpeed q M := mul_nonneg (by norm_num) hU₀
  have hF : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      MeasurePreserving (BoundedEulerFlow.inverse (w₀ n) R (X n) t) volume volume := by
    intro n t ht
    exact ((FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX n).inverse_at t ht).inverse_measurePreserving
  have hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (Y t) volume volume :=
    fun t ht => (hFlow.inverse_at t ht).inverse_measurePreserving
  have hOpen : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioo 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ 2 * lqSpeed q M :=
    hspeed.filter_mono (ae_mono (Measure.prod_mono
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl))
  have hDispF : ∀ n t, t ∈ Icc (0 : ℝ) 1 → ∀ᵐ x ∂volume,
      ‖BoundedEulerFlow.inverse (w₀ n) R (X n) t x - x‖ ≤ 2 * lqSpeed q M := by
    intro n t ht
    filter_upwards [inverse_displacement_of_initial_lq_bound
      (h1 n) (hTop n) (hs n) (hX n) (by linarith : 2 < q) (hM n) t ht] with x hx
    exact hx.trans (by linarith)
  have hDispG : ∀ t, t ∈ Icc (0 : ℝ) 1 → ∀ᵐ x ∂volume,
      ‖Y t x - x‖ ≤ 2 * lqSpeed q M := by
    intro t ht
    filter_upwards [hFlow.inverse_displacement_of_spacetime_ae_bound hU hOpen t ht] with x hx
    exact hx.trans (mul_le_of_le_one_right hU ht.2)
  have hcar := hInit1.ae_zero_outside_of_common_support Metric.isClosed_closedBall.measurableSet
    (fun n => Eventually.of_forall (hs n))
  have hcarOpen : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (0 : Plane) (max R 0 + 1) → ν x = 0 := by
    filter_upwards [hcar] with x hx hxo
    apply hx
    exact fun hxc => hxo (Metric.closedBall_subset_ball (by linarith [le_max_left R 0]) hxc)
  refine ⟨hInv, ?_⟩
  exact uniformStrongLp_one_and_q_of_inverse_compositions (one_lt_of_three_le hq)
    hInit1 hInitq hInv hF hG hU (by positivity : 0 < max R 0 + 1)
    hDispF hDispG hcarOpen (fun n t _ => Eventually.of_forall fun _ => rfl)
    (fun n => BoundedEulerTransport.strongLp (h1 n) (hTop n) (hs n) (hX n) 1 (by simp) (by simp))
    (fun n => BoundedEulerTransport.strongLp (h1 n) (hTop n) (hs n) (hX n)
      (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) ENNReal.ofReal_ne_top)

end EulerLean.Euler.FiniteEulerFlowStrongTransport
