import EulerLean.Euler.IntervalCanonicalRegularFlow
import EulerLean.Euler.IntervalCanonicalFieldRegularity
import EulerLean.Euler.ActiveLocalizedTransport

/-!
# Constructing the canonical auxiliary flow for active transport

Actual prescribed vorticity classes construct an auxiliary canonical MP
regular flow on the ORIGINAL physical interval. Genuine support-weighted
spacetime agreement with an arbitrary original physical field then gives
common active-label path agreement and full exact transport of the SAME
nonnegative density. No auxiliary flow, speed, Osgood modulus, original
field regularity or global equality of fields is supplied.

The prescribed canonical vorticity path and its actual norm certificates
remain explicit analytic data. Deriving them for a localized compact
stream plus transported cluster is a separate construction. No Euler
self-consistency or source concentration conclusion is asserted here.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalActiveLocalization

open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem exists_regularFlow_and_transport {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hpos₀ : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (ω t)))
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2 = canonicalVelocity (ω p.1) p.2) :
    ∃ Z Q : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (ω t)) Z Q ∧
      Flow.ExactTransportOn T μ μ₀ Z ∧
      (∀ᵐ a ∂(volume : Measure Plane), μ₀ a ≠ 0 →
        ∀ t ∈ Icc (0 : ℝ) T, X t a = Z t a) := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨Z, Q, haux⟩ := IntervalCanonicalRegularFlow.exists_regularLagrangianFlow
    hT h1 h3 hc1 hc3 hTop hM
  obtain ⟨_, U, hU, A, hA, C, hC, hrange, hspeed, hmod⟩ :=
    IntervalCanonicalFieldRegularity.source_field_inputs hT.le h1 h3 hc1 hc3 hTop hM
  have hrange' : 2 * U * T ≤ A := by linarith only [hrange]
  have htr := ActiveLocalizedTransport.active_agreement_and_exactTransport
    hT.le hU hA hC hrange' hflow haux htransport hμ₀ hpos₀ hμ hfield hspeed hmod
  exact ⟨Z, Q, haux, htr.2, htr.1⟩

end EulerLean.Euler.CanonicalActiveLocalization
