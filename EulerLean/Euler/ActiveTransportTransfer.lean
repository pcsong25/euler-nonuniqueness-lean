import EulerLean.Euler.IntervalFlow
import EulerLean.Euler.Transport

/-!
# Exact density transport from agreement only on active labels

An actual original MP inverse pair and its exact transport derive current
density integrability, nonnegativity and mass from the initial real L1
nonnegative density. A second map Z need only preserve measure and agree
with X on initially ACTIVE labels. On those labels the density already
transports correctly. On inactive labels its pullback is nonnegative;
mass conservation forces the genuine integrable excess to vanish a.e.

The primary integral-equality theorem for ordered integrable functions
performs this nonnegative zero-integral argument. No indicator measurability,
unit mass, height, compact support, global X=Z, global velocity congruence,
auxiliary-flow existence or auxiliary trajectory law is assumed. The
interval wrappers prove per-time exact transport, with legitimate spatial
null sets depending on time; a common active-label agreement suffices.
-/

namespace EulerLean.Euler.ActiveTransportTransfer

open Set Filter MeasureTheory
open scoped Topology

/-- Current density certificates follow from the actual original inverse
transport, rather than being extra prerequisites for the active-label bridge. -/
theorem properties_of_original_transport {X Y : ℂ → ℂ}
    (hXY : Flow.IsAEMeasurePreservingInverse X Y) {μ μ₀ : ℂ → ℝ}
    (ht : ∀ᵐ a ∂(volume : Measure ℂ), μ (X a) = μ₀ a)
    (hμ₀ : Integrable μ₀ volume) (hpos₀ : ∀ᵐ a ∂(volume : Measure ℂ), 0 ≤ μ₀ a) :
    Integrable μ volume ∧ (∀ᵐ x ∂(volume : Measure ℂ), 0 ≤ μ x) ∧
      (∫ x : ℂ, μ x) = ∫ a : ℂ, μ₀ a := by
  have hY := hXY.inverse_measurePreserving
  have hc := Transport.casimir_conserved_of_inverse (B := fun r : ℝ => r)
    hXY.measurePreserving hY hXY.right_inverse_ae ht hμ₀
  have hback := (hXY.transport_iff μ μ₀).mp ht
  refine ⟨hc.1, ?_, hc.2⟩
  filter_upwards [hback, hY.quasiMeasurePreserving.ae hpos₀] with x hx hp
  rw [hx]
  exact hp

/-- The inactive-label excess is nonnegative, integrable and has zero
integral. Thus agreement only on active initial labels gives ALL-label
AE transport by the genuinely measure-preserving new map. -/
theorem transport_of_active_agreement {X Y Z : ℂ → ℂ}
    (hXY : Flow.IsAEMeasurePreservingInverse X Y) {μ μ₀ : ℂ → ℝ}
    (ht : ∀ᵐ a ∂(volume : Measure ℂ), μ (X a) = μ₀ a)
    (hμ₀ : Integrable μ₀ volume) (hpos₀ : ∀ᵐ a ∂(volume : Measure ℂ), 0 ≤ μ₀ a)
    (hZ : MeasurePreserving Z (volume : Measure ℂ) volume)
    (hactive : ∀ᵐ a ∂(volume : Measure ℂ), μ₀ a ≠ 0 → X a = Z a) :
    ∀ᵐ a ∂(volume : Measure ℂ), μ (Z a) = μ₀ a := by
  obtain ⟨hμ, hpos, hmass⟩ := properties_of_original_transport hXY ht hμ₀ hpos₀
  have hμZ : Integrable (μ ∘ Z) volume := hZ.integrable_comp_of_integrable hμ
  have hle : μ₀ ≤ᵐ[volume] μ ∘ Z := by
    filter_upwards [ht, hactive, hZ.quasiMeasurePreserving.ae hpos] with a hta ha hp
    by_cases hz : μ₀ a = 0
    · simpa only [hz, Function.comp_apply] using hp
    · change μ₀ a ≤ μ (Z a)
      rw [← ha hz, hta]
  have hmap : AEStronglyMeasurable μ (Measure.map Z volume) := by
    rw [hZ.map_eq]
    exact hμ.aestronglyMeasurable
  have hmassZ : (∫ a : ℂ, (μ ∘ Z) a) = ∫ a : ℂ, μ₀ a := by
    calc
      _ = ∫ x : ℂ, μ x := by
        simpa only [hZ.map_eq, Function.comp_apply] using
          (integral_map hZ.measurable.aemeasurable hmap).symm
      _ = _ := hmass
  exact ((integral_eq_iff_of_ae_le hμ₀ hμZ hle).mp hmassZ.symm).symm

/-- Per-time active agreement is already sufficient on ANY original
interval, including time zero and a zero-length interval. Only the new
maps' true MP property is required; no new RLF is postulated. -/
theorem exactTransportOn_of_active_agreement {T : ℝ} {u X Y Z : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (ht : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hpos₀ : ∀ᵐ a ∂(volume : Measure ℂ), 0 ≤ μ₀ a)
    (hZ : ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Z t) (volume : Measure ℂ) volume)
    (hactive : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ᵐ a ∂(volume : Measure ℂ), μ₀ a ≠ 0 → X t a = Z t a) :
    Flow.ExactTransportOn T μ μ₀ Z := by
  intro t htm
  exact transport_of_active_agreement (hflow.inverse_at t htm) (ht t htm) hμ₀ hpos₀
    (hZ t htm) (hactive t htm)

/-- ONE common active-label agreement, as supplied by a genuine weighted
trajectory comparison, therefore transfers all closed-time exact transport. -/
theorem exactTransportOn_of_common_active_agreement {T : ℝ} {u X Y Z : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (ht : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hpos₀ : ∀ᵐ a ∂(volume : Measure ℂ), 0 ≤ μ₀ a)
    (hZ : ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Z t) (volume : Measure ℂ) volume)
    (hactive : ∀ᵐ a ∂(volume : Measure ℂ), μ₀ a ≠ 0 →
      ∀ t ∈ Icc (0 : ℝ) T, X t a = Z t a) :
    Flow.ExactTransportOn T μ μ₀ Z :=
  exactTransportOn_of_active_agreement hflow ht hμ₀ hpos₀ hZ
    (fun t htm => hactive.mono fun _a ha hne => ha hne t htm)

end EulerLean.Euler.ActiveTransportTransfer
