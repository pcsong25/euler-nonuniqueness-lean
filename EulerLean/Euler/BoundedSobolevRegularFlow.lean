import EulerLean.Euler.JointDriftApproximationPacket
import EulerLean.Euler.GenericRegularFlowLimit

/-! Original-data existence of an invertible measure-preserving flow
for a bounded divergence-free Sobolev drift on physical[0,1]. Every approximation
input is derived internally; no approximate or limiting flow is an input.
This is the existence ingredient cited by source Lemma6.4, not its original-
sequence inverse convergence or the exact Euler main theorem. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.BoundedSobolevRegularFlow
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem exists_regularFlow {u : ℝ → Plane → Plane}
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
          (∫ z : Plane, fderiv ℝ ψ z (u t z)) = 0) :
    ∃ F Y : ℝ → Plane → Plane,
      Measurable (Function.uncurry F) ∧ StronglyMeasurable (Function.uncurry Y) ∧
      Flow.IsInvertibleRegularLagrangianFlow u F Y ∧
      (∀ R : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (Metric.ball (0 : Plane) R))) ∧
      (∀ᵐ x ∂volume, ∀ t : ℝ, ‖F t x - x‖ ≤ U) ∧
      (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ‖F t x - x‖ ≤ U * t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume, ‖Y t x - x‖ ≤ U * t := by
  have hData := JointDriftApproximationPacket.approximation_data
    hU hq hu hspeed hJm hWeakLp hNI hdiv
  have hR := GenericRegularFlowLimit.exists_regularFlow hU hq
    hData.1
    hData.2.1
    hData.2.2.1
    hData.2.2.2.1
    hData.2.2.2.2.1
    hData.2.2.2.2.2.1
    hData.2.2.2.2.2.2.1
    hData.2.2.2.2.2.2.2.1
    hData.2.2.2.2.2.2.2.2.1
    hData.2.2.2.2.2.2.2.2.2.1
    hData.2.2.2.2.2.2.2.2.2.2 hu
  obtain ⟨Y, hYm, hY, hn, hconvY, Z, hZm, hZjoint, hZLp, φ, hφ, hZconv, hInv,
    hFm, hFlow, hDisp⟩ := hR
  have hOpen : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioo 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U :=
    hspeed.filter_mono (ae_mono (Measure.prod_mono
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl))
  exact ⟨CurveFlowRealization.map zero_le_one Z, Y, hFm, hYm, hFlow, hY, hDisp,
    hFlow.displacement_of_spacetime_ae_bound hU hOpen,
    hFlow.inverse_displacement_of_spacetime_ae_bound hU hOpen⟩

end EulerLean.Euler.BoundedSobolevRegularFlow
