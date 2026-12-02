import EulerLean.Euler.RenormalizationExtension

/-!
# Bounded renormalizations without a derivative-support restriction

Source: the pathwise renormalization argument and extension in Lemma 6.5,
PDF p. 67, arXiv:2610.40553v1.

A continuous bounded renormalization has an integrable centered composition when
the datum has finite essential support. A globally Lipschitz renormalization has
an integrable centered composition for every `L¹` datum. The actual constant-offset
transport theorem then proves both tested integrability and the initial-boundary
equation. No global integrability of a nonzero constant offset is imposed.
-/

namespace EulerLean.Euler

open MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

/-- A continuous bounded composition, centered at its value at zero, is genuinely
integrable when the datum vanishes a.e. outside a measurable finite-measure set. -/
theorem integrable_centered_comp_of_finite_essential_support
    {a₀ : ℂ → ℝ} (ha₀ : AEStronglyMeasurable a₀ volume) {S : Set ℂ}
    (hS : MeasurableSet S) (hfinite : (volume : Measure ℂ) S < ⊤)
    (hsupport : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ S → a₀ x = 0)
    {B : ℝ → ℝ} (hB : Continuous B) (hbounded : ∃ C : ℝ, ∀ r : ℝ, |B r| ≤ C) :
    Integrable (fun x : ℂ ↦ B (a₀ x) - B 0) volume := by
  obtain ⟨C, hC⟩ := hbounded
  have hconstant : IntegrableOn (fun _ : ℂ ↦ C + |B 0|) S volume :=
    integrableOn_const hfinite.ne
  have hdom : Integrable (S.indicator (fun _ : ℂ ↦ C + |B 0|)) volume :=
    hconstant.integrable_indicator hS
  apply hdom.mono' ((hB.comp_aestronglyMeasurable ha₀).sub aestronglyMeasurable_const)
  filter_upwards [hsupport] with x hx
  change ‖B (a₀ x) - B 0‖ ≤ S.indicator (fun _ : ℂ ↦ C + |B 0|) x
  by_cases hxs : x ∈ S
  · rw [indicator_of_mem hxs]
    have hsub : ‖B (a₀ x) - B 0‖ ≤ |B (a₀ x)| + |B 0| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (B (a₀ x)) (B 0)
    exact hsub.trans (add_le_add (hC (a₀ x)) le_rfl)
  · rw [indicator_of_notMem hxs, hx hxs, sub_self, norm_zero]

/-- In particular, any finite open support ball suffices; the radius and support
condition are about the datum, without requiring boundedness of that datum. -/
theorem integrable_centered_comp_of_essential_support_ball
    {a₀ : ℂ → ℝ} (ha₀ : AEStronglyMeasurable a₀ volume) (R : ℝ)
    (hsupport : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ Metric.ball 0 R → a₀ x = 0)
    {B : ℝ → ℝ} (hB : Continuous B) (hbounded : ∃ C : ℝ, ∀ r : ℝ, |B r| ≤ C) :
    Integrable (fun x : ℂ ↦ B (a₀ x) - B 0) volume :=
  integrable_centered_comp_of_finite_essential_support ha₀ Metric.isOpen_ball.measurableSet
    measure_ball_lt_top hsupport hB hbounded

/-- A proved global Lipschitz bound gives centered integrability directly from
the actual `L¹` datum, with no support or bounded-renormalization assumption. -/
theorem integrable_centered_comp_of_lipschitz
    {a₀ : ℂ → ℝ} (ha₀ : Integrable a₀ volume) {B : ℝ → ℝ} {K : ℝ≥0}
    (hB : LipschitzWith K B) : Integrable (fun x : ℂ ↦ B (a₀ x) - B 0) volume := by
  apply (ha₀.norm.const_mul (K : ℝ)).mono'
    ((hB.continuous.comp_aestronglyMeasurable ha₀.aestronglyMeasurable).sub
      aestronglyMeasurable_const)
  exact Filter.Eventually.of_forall fun x ↦ by
    change ‖B (a₀ x) - B 0‖ ≤ (K : ℝ) * ‖a₀ x‖
    simpa only [dist_eq_norm, sub_zero] using hB.dist_le_mul (a₀ x) 0

/-- All continuous globally bounded renormalizations satisfy the genuine
initial-boundary weak equation, with arbitrary value at zero and no condition
on derivative support. This predicate does not assert an existence theorem. -/
def HasContinuousBoundedRenormalizedTransport (a : ℝ → ℂ → ℝ) (a₀ : ℂ → ℝ)
    (u : ℝ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ → ℝ, Continuous B → (∃ C : ℝ, ∀ r : ℝ, |B r| ≤ C) →
    HasWeakTransportWithInitial (fun t x ↦ B (a t x)) (fun x ↦ B (a₀ x)) u

/-- Every bounded `C¹` renormalization is included by its actual continuity and
boundedness, regardless of whether its derivative has compact support. -/
theorem HasContinuousBoundedRenormalizedTransport.c1
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} {u : ℝ → ℂ → ℂ}
    (h : HasContinuousBoundedRenormalizedTransport a a₀ u) {B : ℝ → ℝ}
    (hB : ContDiff ℝ 1 B) (hbounded : ∃ C : ℝ, ∀ r : ℝ, |B r| ≤ C) :
    HasWeakTransportWithInitial (fun t x ↦ B (a t x)) (fun x ↦ B (a₀ x)) u :=
  h B hB.continuous hbounded

/-- The previously proved compact-derivative source class is contained in this
broader bounded class; no converse is asserted by this elementary inclusion. -/
theorem HasContinuousBoundedRenormalizedTransport.source_class
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} {u : ℝ → ℂ → ℂ}
    (h : HasContinuousBoundedRenormalizedTransport a a₀ u) :
    HasBoundedRenormalizedTransport a a₀ u :=
  fun B hB hbounded _ ↦ h B hB.continuous hbounded

/-- Finite essential support makes the general centered-composition theorem
apply to every continuous bounded renormalization. -/
theorem hasContinuousBoundedRenormalizedTransport_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (ha₀ : AEStronglyMeasurable a₀ volume) {S : Set ℂ} (hS : MeasurableSet S)
    (hfinite : (volume : Measure ℂ) S < ⊤)
    (hsupport : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ S → a₀ x = 0)
    (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    HasContinuousBoundedRenormalizedTransport a a₀ u := by
  intro B hB hbounded
  exact hasWeakTransportWithInitial_continuous_centered_of_flow hflow htransport ha hdiv hu hU hspeed hB
    (integrable_centered_comp_of_finite_essential_support ha₀ hS hfinite hsupport hB hbounded)

/-- Globally Lipschitz renormalizations are also valid, with their centered
initial integrability proved from `L¹`. They need not be bounded or compactly supported. -/
theorem hasWeakTransportWithInitial_lipschitz_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (ha₀ : Integrable a₀ volume) (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U)
    {B : ℝ → ℝ} {K : ℝ≥0} (hB : LipschitzWith K B) :
    HasWeakTransportWithInitial (fun t x ↦ B (a t x)) (fun x ↦ B (a₀ x)) u :=
  hasWeakTransportWithInitial_continuous_centered_of_flow hflow htransport ha hdiv hu hU hspeed
    hB.continuous (integrable_centered_comp_of_lipschitz ha₀ hB)

/-- The canonical construction proves the speed bound and then all continuous
bounded renormalizations for a finite-essential-support datum. -/
theorem hasContinuousBoundedRenormalizedTransport_of_canonical_flow
    {q : ℝ} (hq : 2 < q) {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (hcanonical : IsCanonicalVelocity ω u) (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hω : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ ω z.1 z.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    (hω₀1 : MemLp ω₀ 1 volume) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume)
    {S : Set ℂ} (hS : MeasurableSet S) (hfinite : (volume : Measure ℂ) S < ⊤)
    (hsupport : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ S → ω₀ x = 0) :
    HasContinuousBoundedRenormalizedTransport ω ω₀ u := by
  obtain ⟨U, hU, hspeed⟩ := canonical_spacetime_speed_bound_of_flow hq hflow htransport
    hcanonical hu hω₀1 hω₀q
  exact hasContinuousBoundedRenormalizedTransport_of_flow hflow htransport hω
    hω₀1.aestronglyMeasurable hS hfinite hsupport hdiv hu hU hspeed

/-- For globally Lipschitz renormalizations, the canonical version needs no
support assumption. Centered initial integrability is proved from actual `L¹`. -/
theorem hasWeakTransportWithInitial_lipschitz_of_canonical_flow
    {q : ℝ} (hq : 2 < q) {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (hcanonical : IsCanonicalVelocity ω u) (hdiv : WeakEquation.IsWeaklyDivergenceFree u)
    (hω : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ ω z.1 z.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    (hω₀1 : MemLp ω₀ 1 volume) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume)
    {B : ℝ → ℝ} {K : ℝ≥0} (hB : LipschitzWith K B) :
    HasWeakTransportWithInitial (fun t x ↦ B (ω t x)) (fun x ↦ B (ω₀ x)) u := by
  obtain ⟨U, hU, hspeed⟩ := canonical_spacetime_speed_bound_of_flow hq hflow htransport
    hcanonical hu hω₀1 hω₀q
  exact hasWeakTransportWithInitial_lipschitz_of_flow hflow htransport hω
    (memLp_one_iff_integrable.mp hω₀1) hdiv hu hU hspeed hB

/-- An evolution from the actual compactly supported datum in the main target
satisfies every continuous bounded renormalization. No derivative-support
condition or zero normalization is imposed. Its declared exponent remains `p > 1`. -/
theorem LagrangianEulerEvolution.continuous_bounded_renormalized_transport
    {p : ℝ} {hp : 1 < p} {ω₀ : ℂ → ℝ} (e : LagrangianEulerEvolution p hp ω₀)
    (hcompact : HasCompactSupport ω₀) {q : ℝ} (hq : 2 < q)
    (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume) :
    HasContinuousBoundedRenormalizedTransport e.vorticity ω₀ e.velocity := by
  have hω₀1 : MemLp ω₀ 1 volume :=
    (memLp_congr_ae e.initialVorticity).mp (e.vorticity_l1.memLp 0 ⟨le_rfl, zero_le_one⟩)
  exact hasContinuousBoundedRenormalizedTransport_of_canonical_flow hq e.regularLagrangianFlow
    e.exactTransport e.canonical e.weakEuler.2 e.vorticity_measurable e.velocity_measurable
    hω₀1 hω₀q (isClosed_tsupport ω₀).measurableSet hcompact.measure_lt_top
    (Filter.Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)

/-- The actual evolution also transports every globally Lipschitz composition,
using the proved centered initial integrability instead of any support hypothesis. -/
theorem LagrangianEulerEvolution.lipschitz_renormalized_transport
    {p : ℝ} {hp : 1 < p} {ω₀ : ℂ → ℝ} (e : LagrangianEulerEvolution p hp ω₀)
    {q : ℝ} (hq : 2 < q) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume)
    {B : ℝ → ℝ} {K : ℝ≥0} (hB : LipschitzWith K B) :
    HasWeakTransportWithInitial (fun t x ↦ B (e.vorticity t x)) (fun x ↦ B (ω₀ x)) e.velocity := by
  have hω₀1 : MemLp ω₀ 1 volume :=
    (memLp_congr_ae e.initialVorticity).mp (e.vorticity_l1.memLp 0 ⟨le_rfl, zero_le_one⟩)
  exact hasWeakTransportWithInitial_lipschitz_of_canonical_flow hq e.regularLagrangianFlow
    e.exactTransport e.canonical e.weakEuler.2 e.vorticity_measurable e.velocity_measurable hω₀1 hω₀q hB

end EulerLean.Euler
