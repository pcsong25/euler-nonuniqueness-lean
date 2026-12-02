import EulerLean.Euler.FiniteEulerInverseIdentities
import EulerLean.Euler.FlowCurveODELimit

/-!
# Actual limiting regular flow for the SAME finite Euler compactness data

Source PDF65-66. Actual finite Euler fields supply their genuine original RLFs,
joint weak-Jacobian factory, finite-q common speed and local drift-L1
convergence to the SAME supplied strong local velocity limit. The genuine
common-label FTC/ODE limit theorem therefore applies to ANY already chosen
whole-curve representative and its actual extraction.

The independently proved every-time inverse identities use the SAME supplied
joint inverse Y, whose whole-sequence local L1 class data are preserved.
Together these give an actual invertible measure-preserving regular
Lagrangian flow of the ORIGINAL chosen u. No limiting flow, ODE, inverse law,
extra field regularity, new velocity representative or inverse selection is
assumed. The existence wrapper selects the forward curve ONCE and keeps Y
unchanged. Physical closed-time data are retained through the actual clamped
real-time realization; no endpoint differentiability is asserted.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerRegularFlow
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

variable {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
  (hum : StronglyMeasurable (Function.uncurry u))
  (hconv : ∀ (S : ℝ) (hS : 0 < S), TendstoUniformly
    (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) S hS t)
    (fun t : Time => ((hu S hS).memLp t t.2).toLp (u t)) atTop)


include hq h1 hTop hs hX hM hu hum hconv in
theorem trajectories {Z:Plane→C(Time,Plane)} (hZm:StronglyMeasurable Z)
    (hZ:∀ᵐ x ∂volume,LipschitzWith (lqSpeed q M).toNNReal (Z x) ∧
      Z x ⟨0,⟨le_rfl,zero_le_one⟩⟩=x)
    {φ:ℕ→ℕ} (hφ:StrictMono φ)
    (hconvZ:∀ᵐ x ∂volume,∀ε>0,∀ᶠ n in atTop,∀t:Time,
      ‖BoundedEulerFlow.forward (w₀ (φ n)) R (X (φ n)) t x-Z x t‖<ε) :
    ∀ᵐ x ∂volume,
      AbsolutelyContinuousOnInterval (fun t↦CurveFlowRealization.map zero_le_one Z t x) 0 1 ∧
      CurveFlowRealization.map zero_le_one Z 0 x=x ∧
      Integrable (fun t↦u t (CurveFlowRealization.map zero_le_one Z t x))
        ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
      (∀t∈Icc 0 1,CurveFlowRealization.map zero_le_one Z t x=x+
        ∫s in 0..t,u s (CurveFlowRealization.map zero_le_one Z s x)) ∧
      ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (fun s↦CurveFlowRealization.map zero_le_one Z s x)
          (u t (CurveFlowRealization.map zero_le_one Z t x)) t := by
  obtain ⟨J,hJm,hfm,hJ,hJI,hJB⟩:=FiniteEulerWeakJacobian.exists_family hq h1 hTop hs hX hM
  have hD (S:ℝ) (hS:0<S):=LocalDriftL1Convergence.constructed_localError_tendsto
    h1 hTop hs hX hu hum hconv (S:=S) hS
  have hvm:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 1)).prod volume):=
    hum.aestronglyMeasurable.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact FlowCurveODELimit.trajectories zero_le_one (FiniteEulerFlowCauchy.speed_nonneg hM)
    (FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX) hfm hvm
    (FiniteEulerFlowCauchy.closed_speed hq h1 hTop hs hX hM) hZm hZ hφ hconvZ
    (fun S hS↦(hD S hS).1) (fun S hS↦(hD S hS).2)

include hq h1 hTop hs hX hM hYm hY hn hconvY hu hum hconv in
theorem regularFlow {Z:Plane→C(Time,Plane)} (hZm:StronglyMeasurable Z)
    (hZ:∀ᵐ x ∂volume,LipschitzWith (lqSpeed q M).toNNReal (Z x) ∧
      Z x ⟨0,⟨le_rfl,zero_le_one⟩⟩=x)
    {φ:ℕ→ℕ} (hφ:StrictMono φ)
    (hconvZ:∀ᵐ x ∂volume,∀ε>0,∀ᶠ n in atTop,∀t:Time,
      ‖BoundedEulerFlow.forward (w₀ (φ n)) R (X (φ n)) t x-Z x t‖<ε) :
    Flow.IsInvertibleRegularLagrangianFlow u (CurveFlowRealization.map zero_le_one Z) Y := by
  refine ⟨?_,?_,?_⟩
  · exact (CurveFlowRealization.measurable zero_le_one hZm).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  · intro t ht
    have hi:=FiniteEulerInverseIdentities.inverse_at hq h1 hTop hs hX hM hYm hY hn hconvY
      hZm hφ hconvZ ⟨t,ht⟩
    have he:CurveFlowRealization.map zero_le_one Z t=(fun x↦Z x ⟨t,ht⟩):=
      funext (CurveFlowRealization.map_eq zero_le_one Z ht)
    rw [he]
    exact hi
  · filter_upwards [trajectories hq h1 hTop hs hX hM hu hum hconv hZm hZ hφ hconvZ] with x hx
    exact ⟨hx.1,hx.2.1,hx.2.2.2.2⟩

include hq h1 hTop hs hX hM hYm hY hn hconvY hu hum hconv in
theorem exists_regularFlow :
    ∃ F:ℝ→Plane→Plane,Measurable (Function.uncurry F) ∧
      Flow.IsInvertibleRegularLagrangianFlow u F Y ∧
      ∀ᵐ x ∂volume,∀t:ℝ,‖F t x-x‖≤lqSpeed q M := by
  obtain ⟨Z,hZm,hZjoint,hZLp,φ,hφ,hZconv,hInv⟩:=
    FiniteEulerInverseIdentities.exists_forward_inverse hq h1 hTop hs hX hM hYm hY hn hconvY hu hum hconv
  have hZ:∀ᵐ x ∂volume,LipschitzWith (lqSpeed q M).toNNReal (Z x) ∧
      Z x ⟨0,⟨le_rfl,zero_le_one⟩⟩=x:=hZconv.mono (fun _ hx↦⟨hx.1,hx.2.1⟩)
  refine ⟨CurveFlowRealization.map zero_le_one Z,CurveFlowRealization.measurable zero_le_one hZm,
    regularFlow hq h1 hTop hs hX hM hYm hY hn hconvY hu hum hconv hZm hZ hφ
      (hZconv.mono fun _ hx↦hx.2.2),?_⟩
  simpa only [mul_one] using CurveFlowRealization.displacement zero_le_one
    (FiniteEulerFlowCauchy.speed_nonneg hM) hZ

end Family
end EulerLean.Euler.FiniteEulerRegularFlow
