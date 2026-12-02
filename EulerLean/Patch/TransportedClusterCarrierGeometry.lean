import EulerLean.Patch.TransportedCarrierLimit
import EulerLean.Patch.ShortTimeTransportCarrier
import EulerLean.Patch.LocalExteriorFieldBounds
import EulerLean.Patch.IntervalCentroidTransport
import EulerLean.Patch.ClusterCorrectedTransport
import Mathlib.Topology.Sequences

/-!
# Actual good carrier prefixes for a transported finite cluster

Source: the support stop in Lemma3.2, PDF pages24 and80. A good prefix
requires only closed own-centroid carriers at every preceding time.
Actual original transport gives strong L1 paths, current memberships and
mass. The genuine endpoint carrier theorem derives first moments and
centroid convergence, preserving the SAME radius. This proves closedness
and compactness without any supplied center continuity or closure rule.

For a finite cluster the given smooth exterior neighborhood and actual
initial centroid identity yield a local physical speed on fixed initial
balls. A true local-speed first-exit argument then constructs a positive
good prefix. Initial and target radii precede this qualitative speed.
There is no pair separation condition, future carrier, original global
speed, auxiliary flow, or concentration estimate in these hypotheses.
-/

noncomputable section
namespace EulerLean.Patch.TransportedClusterCarrierGeometry

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

def goodTimes {ι : Type*} (T R : ℝ) (μ : ι → ℝ → Plane → ℝ) : Set (Icc (0 : ℝ) T) :=
  {τ | ∀ t ∈ Icc (0 : ℝ) (τ : ℝ), ∀ i,
    ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0}

theorem mem_of_le {ι : Type*} {T R : ℝ} {μ : ι → ℝ → Plane → ℝ}
    {σ τ : Icc (0 : ℝ) T} (hτ : τ ∈ goodTimes T R μ) (hστ : σ ≤ τ) :
    σ ∈ goodTimes T R μ :=
  fun t ht i => hτ t ⟨ht.1, ht.2.trans hστ⟩ i

theorem isClosed_goodTimes {ι : Type*} {T R : ℝ} (hR : 0 ≤ R)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) :
    IsClosed (goodTimes T R μ) := by
  apply IsSeqClosed.isClosed
  intro ts τ hts hlim
  have hreal : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ : ℝ)) :=
    (continuous_subtype_val.tendsto τ).comp hlim
  have hendpoint (i : ι) :=
    TransportedCarrierLimit.centroid_and_carrier hR hflow (htransport i)
      (h1 i) (hTop i) (hmass i) τ.property (fun n => (ts n).property) hreal
      (fun n => hts n (ts n) ⟨(ts n).property.1, le_rfl⟩ i)
  intro t ht i
  by_cases heq : t = (τ : ℝ)
  · subst t
    exact (hendpoint i).2.2
  · have hlt : t < (τ : ℝ) := lt_of_le_of_ne ht.2 heq
    obtain ⟨n, hn⟩ := (hreal.eventually (lt_mem_nhds hlt)).exists
    exact hts n t ⟨ht.1, hn.le⟩ i

theorem isCompact_goodTimes {ι : Type*} {T R : ℝ} (hR : 0 ≤ R)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) :
    IsCompact (goodTimes T R μ) :=
  (isClosed_goodTimes hR hflow htransport h1 hTop hmass).isCompact

/-- A uniform LOCAL bound on fixed initial balls gives a genuine positive
good prefix. No future carrier or centroid regularity is supplied. -/
theorem exists_of_local_speed {ι : Type*} {T σ ρ Rstar r U : ℝ}
    (hσ : 0 < σ) (hσT : σ ≤ T) (hρ : 0 ≤ ρ ∧ ρ < Rstar)
    (hRr : Rstar < r) (hU : 0 ≤ U)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hsupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y) ρ → μ₀ i x = 0)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) σ, ∀ i x,
      x ∈ Metric.closedBall (∫ y : Plane, μ₀ i y • y) r → ‖u t x‖ ≤ U) :
    ∃ τ : Icc (0 : ℝ) T, 0 < (τ : ℝ) ∧ τ ∈ goodTimes T Rstar μ ∧
      ∀ t ∈ Icc (0 : ℝ) (τ : ℝ), ∀ i,
        Integrable (fun x : Plane => μ i t x • x) volume ∧
        ‖centers μ i t - (∫ y : Plane, μ₀ i y • y)‖ ≤ U * t := by
  have hden : 0 < 4 * (U + 1) := by positivity
  let τ := min σ ((Rstar - ρ) / (4 * (U + 1)))
  have hτ : 0 < τ := lt_min hσ (div_pos (sub_pos.mpr hρ.2) hden)
  have hτσ : τ ≤ σ := min_le_left _ _
  have hbound : ρ + 2 * U * τ < Rstar := by
    have hh := (le_div_iff₀ hden).mp (min_le_right σ ((Rstar - ρ) / (4 * (U + 1))))
    nlinarith only [hh, hτ.le, hρ.2]
  have hsmall : ρ + U * τ < r := by
    have huτ : 0 ≤ U * τ := mul_nonneg hU hτ.le
    linarith only [hbound, hRr, huτ]
  have hp (i : ι) := ShortTimeTransportCarrier.carrier_and_centroid hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ⟨hτ.le, hτσ.trans hσT⟩
    ⟨hρ.1, hρ.2.trans hRr⟩ hU (hsupport i)
    (fun t ht x hx => hspeed t ⟨ht.1, ht.2.trans hτσ⟩ i x hx) hsmall
  refine ⟨⟨τ, hτ.le, hτσ.trans hσT⟩, hτ, ?_, ?_⟩
  · intro t ht i
    have hRadius : ρ + 2 * U * t < Rstar := by
      have hh := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * U)
      linarith only [hh, hbound]
    filter_upwards [(hp i t ht).2.2.2] with x hx
    exact fun hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall hRadius.le hin))
  · intro t ht i
    exact ⟨(hp i t ht).1, (hp i t ht).2.1⟩

/-- The source moving exterior tubes at time zero give the required fixed
initial neighborhood through the actual initial centroid identity. -/
theorem exists_positive_goodTime {ι : Type*} [Fintype ι] {T ρ Rstar r : ℝ}
    (hT : 0 < T) (hρ : 0 ≤ ρ ∧ ρ < Rstar) (hRr : Rstar < r)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hsupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y) ρ → μ₀ i x = 0)
    (V : ℝ → Plane → Plane)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
      x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S) :
    ∃ τ : Icc (0 : ℝ) T, 0 < (τ : ℝ) ∧ τ ∈ goodTimes T Rstar μ ∧
      ∀ t ∈ Icc (0 : ℝ) (τ : ℝ), ∀ i,
        Integrable (fun x : Plane => μ i t x • x) volume := by
  let c (i : ι) : Plane := ∫ y : Plane, μ₀ i y • y
  have hc (i : ι) : centers μ i 0 = c i :=
    IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
  have hr : 0 < r := hρ.1.trans_lt (hρ.2.trans hRr)
  have hInitial : ∀ i x, x ∈ Metric.closedBall (c i) r → (0, x) ∈ S := by
    intro i x hx
    apply hTube 0 ⟨le_rfl, hT.le⟩ i x
    rw [hc i]
    exact Metric.closedBall_subset_closedBall (by linarith only [hr]) hx
  obtain ⟨σ, hσ, hσT, U, hU, hspeed⟩ :=
    LocalExteriorFieldBounds.exists_local_physical_speed hT ε hflow htransport
      h1 hTop c r hS hV.continuousOn hInitial hfield
  obtain ⟨τ, hτ, hg, hFirst⟩ := exists_of_local_speed hσ hσT hρ hRr hU
    hflow htransport h1 hTop hpos hmass hsupport hspeed
  exact ⟨τ, hτ, hg, fun t ht i => (hFirst t ht i).1⟩

end EulerLean.Patch.TransportedClusterCarrierGeometry
