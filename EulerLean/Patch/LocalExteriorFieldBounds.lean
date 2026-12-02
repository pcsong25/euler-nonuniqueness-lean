import EulerLean.Patch.TransportedClusterCanonicalRegularity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Actual local physical speed before any moving-center regularity

An open smooth neighborhood of the INITIAL finite union of closed balls
contains a genuine short closed time slab over those SAME fixed balls.
Compactness supplies a finite local exterior bound. The signed transported
cluster has an independently proved finite global canonical bound from
the original arbitrary-velocity RLF and initial L1/L-infinity data.
Their actual sum therefore has a finite LOCAL speed on a short original
interval. No future support, center continuity, global exterior bound or
original global speed is supplied. The constants here are qualitative,
chosen after the actual field data, not concentration constants.
-/

noncomputable section
namespace EulerLean.Patch.LocalExteriorFieldBounds

open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem exists_initial_slab {ι : Type*} [Finite ι] (b : ι → Plane) (R : ℝ)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContinuousOn V S)
    (hInitial : ∀ i x, x ∈ Metric.closedBall (b i) R → (0, x) ∈ S) :
    ∃ τ > 0, (Icc (0 : ℝ) τ ×ˢ (⋃ i, Metric.closedBall (b i) R)) ⊆ S ∧
      ∃ U ≥ 0, ∀ t ∈ Icc (0 : ℝ) τ, ∀ i x, x ∈ Metric.closedBall (b i) R → ‖V (t, x)‖ ≤ U := by
  let K : Set (ℝ × Plane) := ⋃ i, ({0} : Set ℝ) ×ˢ Metric.closedBall (b i) R
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_singleton.prod (isCompact_closedBall _ _)
  have hKS : K ⊆ S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have ht : p.1 = 0 := mem_singleton_iff.mp hi.1
    simpa only [← ht] using hInitial i p.2 hi.2
  obtain ⟨δ, hδ, hδS⟩ := hK.exists_thickening_subset_open hS hKS
  let τ := δ / 2
  have hτ : 0 < τ := half_pos hδ
  have hBox : (Icc (0 : ℝ) τ ×ˢ (⋃ i, Metric.closedBall (b i) R)) ⊆ S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp.2
    apply hδS
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(0, p.2), mem_iUnion.mpr ⟨i, ⟨mem_singleton _, hi⟩⟩, ?_⟩
    have hd : dist p.1 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1.1]
      have ht := hp.1.2
      dsimp only [τ] at ht
      linarith only [ht, hδ]
    simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist p.1 0)] using hd
  have hCompact : IsCompact (Icc (0 : ℝ) τ ×ˢ (⋃ i, Metric.closedBall (b i) R)) :=
    isCompact_Icc.prod (isCompact_iUnion fun i => isCompact_closedBall _ _)
  obtain ⟨U, hU⟩ := hCompact.exists_bound_of_continuousOn (hV.mono hBox)
  exact ⟨τ, hτ, hBox, max U 0, le_max_right _ _, fun t ht i x hx =>
    (hU (t, x) ⟨ht, mem_iUnion.mpr ⟨i, hx⟩⟩).trans (le_max_left _ _)⟩

theorem exists_local_physical_speed {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (b : ι → Plane) (R : ℝ) {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)}
    (hS : IsOpen S) (hV : ContinuousOn V S)
    (hInitial : ∀ i x, x ∈ Metric.closedBall (b i) R → (0, x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V (t, x)) :
    ∃ τ > 0, τ ≤ T ∧ ∃ U ≥ 0,
      ∀ t ∈ Icc (0 : ℝ) τ, ∀ i x, x ∈ Metric.closedBall (b i) R → ‖u t x‖ ≤ U := by
  obtain ⟨σ, hσ, _, Uv, hUv, hVbound⟩ := exists_initial_slab b R hS hV hInitial
  obtain ⟨_, Uc, hUc, _, _, _, _, _, hCluster, _⟩ :=
    TransportedClusterCanonicalRegularity.source_field_inputs hT.le ε hflow htransport h1 hTop
  refine ⟨min T σ, lt_min hT hσ, min_le_left _ _, Uc + Uv, add_nonneg hUc hUv, ?_⟩
  intro t ht i x hx
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have htσ : t ∈ Icc (0 : ℝ) σ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  rw [hfield t htT x]
  exact (norm_add_le _ _).trans (add_le_add (hCluster t htT x) (hVbound t htσ i x hx))

end EulerLean.Patch.LocalExteriorFieldBounds
