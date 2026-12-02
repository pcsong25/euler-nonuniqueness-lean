import EulerLean.Patch.TransportedCarrierLimit
import EulerLean.Patch.NeutralPairCentroidDynamics
import Mathlib.Topology.Sequences

/-!
# Actual closed good-prefix geometry for a transported pair

The good physical times require closed own-centroid carriers and weak
pair separation at EVERY preceding physical time. Strong L1 classes are
derived from the original regular flow. At a limit of good endpoints,
the genuine carrier-limit theorem derives the actual limiting centroids,
their first moments and the SAME closed carriers before separation is
passed to the limit. No pointwise density convergence is assumed.

Every strictly earlier time belongs to some approximating good prefix.
This proves the whole limiting prefix good, without original speed,
global centroid continuity, first-hit, concentration or closure oracles.
The good set may be empty; no initial support assumption is required.
-/

noncomputable section
namespace EulerLean.Patch.ClosedTransportedPairGeometry

open Set Filter MeasureTheory TransportMoment NeutralPairCentroidDynamics
open scoped ENNReal Topology

def goodTimes (T R ellMinus ellPlus : ℝ) (μ : Fin 2 → ℝ → Plane → ℝ) :
    Set (Icc (0 : ℝ) T) :=
  {τ | ∀ t ∈ Icc (0 : ℝ) (τ : ℝ),
    (∀ i : Fin 2, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0) ∧
    ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus}

/-- Prefix geometry is inherited by every smaller physical prefix. -/
theorem mem_of_le {T R ellMinus ellPlus : ℝ} {μ : Fin 2 → ℝ → Plane → ℝ}
    {σ τ : Icc (0 : ℝ) T} (hτ : τ ∈ goodTimes T R ellMinus ellPlus μ)
    (hστ : σ ≤ τ) : σ ∈ goodTimes T R ellMinus ellPlus μ :=
  fun t ht => hτ t ⟨ht.1, ht.2.trans hστ⟩

/-- Actual MP transport and initial L1/L-infinity unit mass suffice for
closedness. No future centroid continuity or velocity bound is supplied. -/
theorem isClosed_goodTimes {T R ellMinus ellPlus : ℝ} (hR : 0 ≤ R)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) :
    IsClosed (goodTimes T R ellMinus ellPlus μ) := by
  apply IsSeqClosed.isClosed
  intro ts τ hts hlim
  have hreal : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ : ℝ)) :=
    (continuous_subtype_val.tendsto τ).comp hlim
  have hendpoint (i : Fin 2) :=
    TransportedCarrierLimit.centroid_and_carrier hR hflow (htransport i)
      (h1 i) (hTop i) (hmass i) τ.property (fun n => (ts n).property) hreal
      (fun n => (hts n (ts n) ⟨(ts n).property.1, le_rfl⟩).1 i)
  have hdist : Tendsto (fun n => ‖separation μ (ts n)‖) atTop
      (𝓝 ‖separation μ τ‖) :=
    ((hendpoint 0).2.1.sub (hendpoint 1).2.1).norm
  have hsep : ellMinus / 2 ≤ ‖separation μ τ‖ ∧ ‖separation μ τ‖ ≤ 2 * ellPlus := by
    refine ⟨ge_of_tendsto hdist ?_, le_of_tendsto hdist ?_⟩
    · exact Eventually.of_forall fun n => (hts n (ts n) ⟨(ts n).property.1, le_rfl⟩).2.1
    · exact Eventually.of_forall fun n => (hts n (ts n) ⟨(ts n).property.1, le_rfl⟩).2.2
  intro t ht
  by_cases heq : t = (τ : ℝ)
  · subst t
    exact ⟨fun i => (hendpoint i).2.2, hsep⟩
  · have hlt : t < (τ : ℝ) := lt_of_le_of_ne ht.2 heq
    obtain ⟨n, hn⟩ := (hreal.eventually (lt_mem_nhds hlt)).exists
    exact hts n t ⟨ht.1, hn.le⟩

/-- The actual good-prefix set is compact even if it is empty. -/
theorem isCompact_goodTimes {T R ellMinus ellPlus : ℝ} (hR : 0 ≤ R)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) :
    IsCompact (goodTimes T R ellMinus ellPlus μ) :=
  (isClosed_goodTimes hR hflow htransport h1 hTop hmass).isCompact

end EulerLean.Patch.ClosedTransportedPairGeometry
