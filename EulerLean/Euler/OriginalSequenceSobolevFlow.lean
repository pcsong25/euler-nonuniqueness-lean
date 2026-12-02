import EulerLean.Euler.BoundedSobolevRegularFlow
import EulerLean.Euler.InverseFlowConvergence

/-! Original-data flows and original-sequence inverse comparison.
Each original drift and the target obtain their actual flows internally from
original bounded, weakly divergence-free Sobolev data. The target inverse is
kept unchanged in the literal terminal-uniform convergence predicate (6.8).
No original-family flow, inverse convergence, inverse continuity or uniqueness
certificate is an ordinary input. The all-real displacement is solely the
retained clamp representation, not an outside-unit ODE claim. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.OriginalSequenceSobolevFlow
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem exists_flows_and_inverse_convergence {u : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane} {U q : ℝ}
    (hU : 0 ≤ U) (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U)
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hWeakLp : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hdiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun z : Plane => fderiv ℝ ψ z (u t z)) volume ∧
          (∫ z : Plane, fderiv ℝ ψ z (u t z)) = 0)
    {un : ℕ → ℝ → Plane → Plane}
    {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane} {K : ℝ}
    (hun : ∀ n, AEStronglyMeasurable (Function.uncurry (un n))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeedn : ∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖un n z.1 z.2‖ ≤ U)
    (hJnm : ∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hWeakLpn : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t) ∧
        MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hNIn : ∀ n, Integrable
      (fun t => (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hBn : ∀ n, (∫ t in Icc 0 1,
      (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K)
    (hdivn : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun z : Plane => fderiv ℝ ψ z (un n t z)) volume ∧
          (∫ z : Plane, fderiv ℝ ψ z (un n t z)) = 0)
    (hlocal : ∀ S > 0, ∀ n, Integrable
      (fun z : ℝ × Plane => ‖un n z.1 z.2 - u z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod
        (volume.restrict (Metric.ball (0 : Plane) S))))
    (herror : ∀ S > 0, Tendsto
      (fun n => BackwardFlowConvergence.localError 1 S (un n) u) atTop (𝓝 0)) :
    ∃ Xn Yn : ℕ → ℝ → Plane → Plane, ∃ F Y : ℝ → Plane → Plane,
      (∀ n, Measurable (Function.uncurry (Xn n)) ∧
        StronglyMeasurable (Function.uncurry (Yn n)) ∧
        Flow.IsInvertibleRegularLagrangianFlow (un n) (Xn n) (Yn n) ∧
        (∀ R : ℝ, StrongLpPath (Yn n) 1 le_rfl
          (volume.restrict (Metric.ball (0 : Plane) R))) ∧
        (∀ᵐ x ∂volume, ∀ t : ℝ, ‖Xn n t x - x‖ ≤ U) ∧
        (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ‖Xn n t x - x‖ ≤ U * t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume, ‖Yn n t x - x‖ ≤ U * t) ∧
      (Measurable (Function.uncurry F) ∧ StronglyMeasurable (Function.uncurry Y) ∧
        Flow.IsInvertibleRegularLagrangianFlow u F Y ∧
        (∀ R : ℝ, StrongLpPath Y 1 le_rfl
          (volume.restrict (Metric.ball (0 : Plane) R))) ∧
        (∀ᵐ x ∂volume, ∀ t : ℝ, ‖F t x - x‖ ≤ U) ∧
        (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ‖F t x - x‖ ≤ U * t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume, ‖Y t x - x‖ ≤ U * t) ∧
      Compactness.UniformLocalInverseConvergence Yn Y := by
  classical
  choose Xn Yn hn using fun n => BoundedSobolevRegularFlow.exists_regularFlow
    hU hq (hun n) (hspeedn n) (hJnm n) (hWeakLpn n) (hNIn n) (hdivn n)
  obtain ⟨F, Y, hTarget⟩ := BoundedSobolevRegularFlow.exists_regularFlow
    hU hq hu hspeed hJm hWeakLp hNI hdiv
  refine ⟨Xn, Yn, F, Y, hn, hTarget, ?_⟩
  exact InverseFlowConvergence.uniformLocalInverseConvergence hU
    (fun n => (hn n).2.2.1) hTarget.2.2.1 hq hun hJnm
    (fun n => (hWeakLpn n).mono fun _ ht => ht.1)
    (fun n => (hWeakLpn n).mono fun _ ht => ht.2)
    hNIn hBn hspeedn hspeed hlocal herror

end EulerLean.Euler.OriginalSequenceSobolevFlow
