import EulerLean.Euler.StaticInverseLimit
import EulerLean.Euler.FiniteEulerInverseMeasurePreserving
import EulerLean.Euler.GlobalForwardFlowCurveLimit

/-!
# Actual every-time inverse identities for the finite Euler compactness maps

Source PDF65-66. The selected forward curve and the SAME previously selected
joint inverse representative are retained. At EACH fixed closed time, the
actual WHOLE-sequence inverse local L1 classes yield a genuine global AE
subsubsequence along the actual forward extraction. The forward uniform
common-label convergence survives this extraction. Actual finite Euler
inverse pairs and their common finite-q displacement then supply EVERY
hypothesis of StaticInverseLimit, proving both whole-plane AE inverse laws.
The internal extraction may depend on time; no common all-time spatial AE
inverse convergence or inverse trajectory regularity is inferred.

The final wrapper constructs ONE forward curve map and ONE strict extraction
from the SAME already chosen velocity limit, while keeping the supplied
inverse Y unchanged. All approximate RLF, Jacobian, speed and local drift
convergence premises are discharged by the actual finite Euler family. No
limiting RLF, inverse identity, limiting ODE or desired map convergence is
assumed. The inverse class data are exactly those already constructed by
FiniteEulerInverseCompactness; selecting Y again is unnecessary.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerInverseIdentities
open Set Filter MeasureTheory BoundedEulerSupport CanonicalLocalTimeCompactness
open scoped ENNReal Topology

section Family
variable {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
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
  (hconvY : ∀ r : ℝ, TendstoUniformly
    (fun n (t : Time) => (hn r n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t))
    (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop)

include hq h1 hTop hs hX hM hYm hY hn hconvY in
theorem inverse_at {Z : Plane → C(Time, Plane)} (hZm : StronglyMeasurable Z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hconvZ : ∀ᵐ x ∂volume, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Time,
      ‖BoundedEulerFlow.forward (w₀ (φ n)) R (X (φ n)) t x - Z x t‖ < ε) :
    ∀ t : Time, Flow.IsAEMeasurePreservingInverse (fun x => Z x t) (Y t) := by
  intro t
  obtain ⟨ψ, hψ, hψlim⟩ := LocalL1Completion.exists_subsequence
    (fun k n => hn ((k : ℝ) + 1) (φ n) t)
    (fun k => (hY ((k : ℝ) + 1)).memLp t t.2)
    (fun k => ((hconvY ((k : ℝ) + 1)).tendsto_at t).comp hφ.tendsto_atTop)
  have hfl : ∀ᵐ x ∂volume, Tendsto
      (fun n => BoundedEulerFlow.forward (w₀ (φ (ψ n))) R (X (φ (ψ n))) t x)
      atTop (𝓝 (Z x t)) := by
    filter_upwards [hconvZ] with x hx
    have ht : Tendsto (fun n => BoundedEulerFlow.forward (w₀ (φ n)) R (X (φ n)) t x)
        atTop (𝓝 (Z x t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hx ε hε] with n hn'
      simpa only [dist_eq_norm] using hn' t
    exact ht.comp hψ.tendsto_atTop
  have hU := FiniteEulerFlowCauchy.speed_nonneg hM
  have hfb (n : ℕ) : ∀ᵐ x ∂volume,
      ‖BoundedEulerFlow.forward (w₀ (φ (ψ n))) R (X (φ (ψ n))) t x - x‖ ≤ lqSpeed q M := by
    filter_upwards [IntervalLogarithmicFlowEstimate.displacement_of_spacetime_bound
      (T := 1) (U := lqSpeed q M) (by norm_num) hU
      (FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX (φ (ψ n)))
      (FiniteEulerFlowCauchy.closed_speed hq h1 hTop hs hX hM (φ (ψ n)))] with x hx
    exact (hx t t.2).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 hU)
  have hgb (n : ℕ) := inverse_displacement_of_initial_lq_bound
    (h1 (φ (ψ n))) (hTop (φ (ψ n))) (hs (φ (ψ n))) (hX (φ (ψ n)))
    (by linarith : 2 < q) (hM (φ (ψ n))) t t.2
  have hfm : Measurable (fun x => Z x t) :=
    ((continuous_eval_const t).comp_stronglyMeasurable hZm).measurable
  have hgm : Measurable (Y t) :=
    (hYm.comp_measurable (measurable_const.prodMk measurable_id)).measurable
  exact StaticInverseLimit.inverse_pair hU hfm hgm
    (fun n => (FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX (φ (ψ n))).inverse_at t t.2)
    hfb hgb hfl hψlim

variable {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
  (hum : StronglyMeasurable (Function.uncurry u))
  (hconv : ∀ (S : ℝ) (hS : 0 < S), TendstoUniformly
    (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) S hS t)
    (fun t : Time => ((hu S hS).memLp t t.2).toLp (u t)) atTop)

include hq h1 hTop hs hX hM hYm hY hn hconvY hu hum hconv in
theorem exists_forward_inverse :
    ∃ Z : Plane → C(Time, Plane), StronglyMeasurable Z ∧
      Measurable (fun p : Time × Plane => Z p.2 p.1) ∧
      (∀ k : ℕ, MemLp Z 1 (LocalL1Completion.ballMeasure k)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ᵐ x ∂volume, LipschitzWith (lqSpeed q M).toNNReal (Z x) ∧
          Z x ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Time,
            ‖BoundedEulerFlow.forward (w₀ (φ n)) R (X (φ n)) t x - Z x t‖ < ε) ∧
        ∀ t : Time, Flow.IsAEMeasurePreservingInverse (fun x => Z x t) (Y t) := by
  obtain ⟨J, hJm, hfm, hJ, hJI, hJB⟩ := FiniteEulerWeakJacobian.exists_family hq h1 hTop hs hX hM
  have hweak (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      CanonicalWeakGradient.IsWeakJacobian (BoundedEulerFlow.field (w₀ n) R (X n) t) (J n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).1
  have hJq (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (J n t) (ENNReal.ofReal q) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hJ n t ht).2.1
  have hD (S : ℝ) (hS : 0 < S) := LocalDriftL1Convergence.constructed_localError_tendsto h1 hTop hs hX hu hum hconv (S := S) hS
  obtain ⟨Z, hZm, hZjoint, hZLp, φ, hφ, hZconv⟩ :=
    GlobalForwardFlowCurveLimit.exists_limit (T := 1) (U := lqSpeed q M)
      (by norm_num) (FiniteEulerFlowCauchy.speed_nonneg hM)
      (FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX) (by linarith : 1 < q)
      hfm (fun n => (hJm n).aestronglyMeasurable) hweak hJq hJI hJB
      (FiniteEulerFlowCauchy.closed_speed hq h1 hTop hs hX hM)
      (fun S hS => (hD S hS).1) (fun S hS => (hD S hS).2)
  refine ⟨Z, hZm, hZjoint, hZLp, φ, hφ, hZconv, ?_⟩
  exact inverse_at hq h1 hTop hs hX hM hYm hY hn hconvY hZm hφ
    (hZconv.mono fun _ hx => hx.2.2)

end Family
end EulerLean.Euler.FiniteEulerInverseIdentities
