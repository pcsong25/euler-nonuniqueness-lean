import EulerLean.Euler.OriginalSequenceSobolevFlow
import EulerLean.Euler.BoundedSobolevFlowUniqueness
import EulerLean.Euler.CompactnessAETransfer

/-! Source Lemma 6.4 assembly, printed65–66 of the frozen manuscript.
The entire original-data header and all once-chosen flow outputs of90 are
retained. Actual uniqueness and terminal-uniform inverse convergence extend to
ANY other chosen actual flows, with no incoming flow or convergence certificate.
The original spatial Sobolev/divergence data are represented by one whole
compact-test weak-Jacobian/divergence packet at AE physical time and a jointly
AE measurable gradient. No equivalence with a separately defined joint
spacetime divergence predicate is assumed here. Operator gradient norms are
finite-dimensional representatives of the source gradient norm. The source representative encoding and its final semantic review are recorded
separately; this does not certify the exact main theorem. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem lemma_6_4 {u : ℝ → Plane → Plane}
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
      Compactness.UniformLocalInverseConvergence Yn Y ∧
      (∀ n (F' Y' : ℝ → Plane → Plane),
        Flow.IsInvertibleRegularLagrangianFlow (un n) F' Y' →
          (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, Xn n t x = F' t x) ∧
            ∀ t ∈ Icc (0 : ℝ) 1, Yn n t =ᵐ[volume] Y' t) ∧
      (∀ F' Y' : ℝ → Plane → Plane,
        Flow.IsInvertibleRegularLagrangianFlow u F' Y' →
          (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, F t x = F' t x) ∧
            ∀ t ∈ Icc (0 : ℝ) 1, Y t =ᵐ[volume] Y' t) ∧
      ∀ (Xn' Yn' : ℕ → ℝ → Plane → Plane) (F' Y' : ℝ → Plane → Plane),
        (∀ n, Flow.IsInvertibleRegularLagrangianFlow (un n) (Xn' n) (Yn' n)) →
          Flow.IsInvertibleRegularLagrangianFlow u F' Y' →
            Compactness.UniformLocalInverseConvergence Yn' Y' := by
  obtain ⟨Xn, Yn, F, Y, hSequence, hTarget, hConvergence⟩ :=
    OriginalSequenceSobolevFlow.exists_flows_and_inverse_convergence
      hU hq hu hspeed hJm hWeakLp hNI hdiv
      hun hspeedn hJnm hWeakLpn hNIn hBn hdivn hlocal herror
  have hSequenceUnique (n : ℕ) (F' Y' : ℝ → Plane → Plane)
      (hOther : Flow.IsInvertibleRegularLagrangianFlow (un n) F' Y') :
      (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, Xn n t x = F' t x) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, Yn n t =ᵐ[volume] Y' t :=
    BoundedSobolevFlowUniqueness.unique_regularFlow hU hq
      (hun n) (hspeedn n) (hJnm n) (hWeakLpn n) (hNIn n) (hdivn n)
      (hSequence n).2.2.1 hOther
  have hTargetUnique (F' Y' : ℝ → Plane → Plane)
      (hOther : Flow.IsInvertibleRegularLagrangianFlow u F' Y') :
      (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, F t x = F' t x) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, Y t =ᵐ[volume] Y' t :=
    BoundedSobolevFlowUniqueness.unique_regularFlow
      hU hq hu hspeed hJm hWeakLp hNI hdiv hTarget.2.2.1 hOther
  refine ⟨Xn, Yn, F, Y, hSequence, hTarget, hConvergence,
    hSequenceUnique, hTargetUnique, ?_⟩
  intro Xn' Yn' F' Y' hSequence' hTarget'
  exact hConvergence.congr_ae
    (fun n t ht => (hSequenceUnique n (Xn' n) (Yn' n) (hSequence' n)).2 t ht)
    (fun t ht => (hTargetUnique F' Y' hTarget').2 t ht)

end EulerLean.Euler
