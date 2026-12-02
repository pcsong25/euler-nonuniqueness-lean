import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The flow and exact-transport ingredients of Definition 1.1

Source: Definition 1.1, p. 3, arXiv:2610.40553v1. The real plane is represented by `ℂ`.
The physical time interval is `[0,1]`; functions outside that interval are unrestricted.

These predicates express actual measure preservation, almost-everywhere inverses, absolute
continuity of trajectories, and the trajectory ODE. They are only the flow and transport part
of Definition 1.1: no Euler momentum equation, canonical-velocity assertion, or continuity in
Lebesgue spaces is asserted here. In particular, this file proves no flow-existence theorem.
-/

namespace EulerLean.Flow

open MeasureTheory Set
open scoped Topology

/-- An explicit measurable inverse modulo null sets of a measure-preserving planar map. -/
structure IsAEMeasurePreservingInverse (X Y : ℂ → ℂ) : Prop where
  measurePreserving : MeasurePreserving X volume volume
  measurable_inverse : Measurable Y
  left_inverse_ae : ∀ᵐ x ∂(volume : Measure ℂ), Y (X x) = x
  right_inverse_ae : ∀ᵐ x ∂(volume : Measure ℂ), X (Y x) = x

/-- The measurable inverse of a measure-preserving map also preserves measure. -/
theorem IsAEMeasurePreservingInverse.inverse_measurePreserving
    {X Y : ℂ → ℂ} (h : IsAEMeasurePreservingInverse X Y) :
    MeasurePreserving Y volume volume := by
  refine ⟨h.measurable_inverse, ?_⟩
  calc
    Measure.map Y volume = Measure.map Y (Measure.map X volume) := by
      rw [h.measurePreserving.map_eq]
    _ = Measure.map (Y ∘ X) volume :=
      Measure.map_map h.measurable_inverse h.measurePreserving.measurable
    _ = Measure.map id volume := Measure.map_congr h.left_inverse_ae
    _ = volume := Measure.map_id

/-- An almost-everywhere invertible, measure-preserving regular Lagrangian flow on `[0,1]`.

`Y t` is an explicit measurable inverse of `X t` modulo planar null sets. A single conull set
of labels satisfies all three trajectory requirements, including absolute continuity on the
whole closed interval. The derivative equation is imposed for almost every interior time.
No exceptional set is required to work simultaneously for the per-time inverse identities.
-/
structure IsInvertibleRegularLagrangianFlow
    (u X Y : ℝ → ℂ → ℂ) : Prop where
  measurable : Measurable (fun p : Icc (0 : ℝ) 1 × ℂ ↦ X p.1.1 p.2)
  inverse_at : ∀ t ∈ Icc (0 : ℝ) 1, IsAEMeasurePreservingInverse (X t) (Y t)
  trajectories : ∀ᵐ x ∂(volume : Measure ℂ),
    AbsolutelyContinuousOnInterval (fun t ↦ X t x) 0 1 ∧
      X 0 x = x ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (fun s ↦ X s x) (u t (X t x)) t

/-- Exact transport at every physical time, with a possibly different null set at each time.

The datum `ω₀` is explicit so that two evolutions can transport the same datum. Equality with
the time-zero vorticity is a separate initial-value assertion in the full evolution interface.
-/
def ExactTransport (ω : ℝ → ℂ → ℝ) (ω₀ : ℂ → ℝ) (X : ℝ → ℂ → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ), ω t (X t x) = ω₀ x

/-- Lagrangian transport is equivalent to the Eulerian formula using the a.e. inverse. -/
theorem IsAEMeasurePreservingInverse.transport_iff
    {X Y : ℂ → ℂ} (h : IsAEMeasurePreservingInverse X Y) (w w₀ : ℂ → ℝ) :
    (∀ᵐ x ∂(volume : Measure ℂ), w (X x) = w₀ x) ↔
      ∀ᵐ x ∂(volume : Measure ℂ), w x = w₀ (Y x) := by
  constructor
  · intro htransport
    filter_upwards [h.inverse_measurePreserving.quasiMeasurePreserving.ae htransport,
      h.right_inverse_ae] with x hx hinverse
    simpa only [hinverse] using hx
  · intro heulerian
    filter_upwards [h.measurePreserving.quasiMeasurePreserving.ae heulerian,
      h.left_inverse_ae] with x hx hinverse
    simpa only [hinverse] using hx

/-- The exact all-time transport identity can be written using the inverse at every time. -/
theorem exactTransport_iff_eulerian
    {X Y : ℝ → ℂ → ℂ} {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsAEMeasurePreservingInverse (X t) (Y t)) :
    ExactTransport ω ω₀ X ↔
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ), ω t x = ω₀ (Y t x) := by
  constructor
  · intro htransport t ht
    exact ((h t ht).transport_iff (ω t) ω₀).mp (htransport t ht)
  · intro heulerian t ht
    exact ((h t ht).transport_iff (ω t) ω₀).mpr (heulerian t ht)

end EulerLean.Flow
