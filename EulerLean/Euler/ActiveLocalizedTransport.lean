import EulerLean.Euler.ActiveLabelVelocityCongruence
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Euler.IntervalContinuousFlow

/-!
# Actual transport along a localized auxiliary flow

An original regular flow and exact density transport give the true auxiliary
ODE along its initially active labels when the two fields agree spacetime
almost everywhere where the current density is nonzero. Genuine AC/AE-ODE
Osgood uniqueness identifies these paths with a GIVEN actual auxiliary RLF,
on one conull label set before all physical times. For nonnegative L1 data,
the proved active-label mass argument transfers full AE exact transport.

The auxiliary RLF, its bounded speed and Osgood modulus are explicit
intermediate hypotheses. Constructing them from an actual compact stream
and the transported density is a separate obligation. No global equality
of the two fields or flows, global RLF of the original maps for the new
field, auxiliary existence, Euler law or concentration theorem is claimed.
-/

noncomputable section
namespace EulerLean.Euler.ActiveLocalizedTransport

open Set Filter MeasureTheory
open scoped Topology

/-- Genuine individual-path uniqueness compares the SAME original
trajectories with an actual auxiliary flow ONLY on initially active labels. -/
theorem active_agreement {T U A C : ℝ} {u v X Y Z Q : ℝ → Plane → Plane}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U * T ≤ A)
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (haux : Flow.IsInvertibleRegularLagrangianFlowOn T v Z Q)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : AEMeasurable μ₀ volume)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2 = v p.1 p.2)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖v t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖v t x - v t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖) :
    ∀ᵐ a ∂(volume : Measure Plane), μ₀ a ≠ 0 →
      ∀ t ∈ Icc (0 : ℝ) T, X t a = Z t a := by
  filter_upwards [Flow.ActiveLabelVelocityCongruence.active_trajectories
    hflow htransport hμ₀ hμ hfield, haux.trajectories] with a ha hza
  intro hactive
  exact IntervalContinuousFlow.ac_trajectories_unique hT hU hA hC hrange hspeed hmod
    ha.1 hza.1 (ha.2.1.trans hza.2.1.symm) (ha.2.2 hactive) hza.2.2

/-- For actual nonnegative L1 data, active path agreement and the actual
auxiliary maps' MP property yield full per-time AE exact transport.
Current integrability, positivity and mass are DERIVED by the transfer lemma. -/
theorem active_agreement_and_exactTransport {T U A C : ℝ} {u v X Y Z Q : ℝ → Plane → Plane}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U * T ≤ A)
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (haux : Flow.IsInvertibleRegularLagrangianFlowOn T v Z Q)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hpos₀ : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2 = v p.1 p.2)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖v t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖v t x - v t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖) :
    (∀ᵐ a ∂(volume : Measure Plane), μ₀ a ≠ 0 →
      ∀ t ∈ Icc (0 : ℝ) T, X t a = Z t a) ∧ Flow.ExactTransportOn T μ μ₀ Z := by
  have hagree := active_agreement hT hU hA hC hrange hflow haux htransport
    hμ₀.aestronglyMeasurable.aemeasurable hμ hfield hspeed hmod
  exact ⟨hagree, ActiveTransportTransfer.exactTransportOn_of_common_active_agreement
    hflow htransport hμ₀ hpos₀ (fun t ht => (haux.inverse_at t ht).measurePreserving) hagree⟩

end EulerLean.Euler.ActiveLocalizedTransport
