import EulerLean.Patch.LocalExteriorFieldBounds

/-!
# Actual local physical speed after any original physical time

The exterior neighborhood is translated in time by its actual continuous
translation map. Compactness gives a local bound near the fixed balls at
the start time. The cluster bound is derived from the ORIGINAL flow and
transport, on the entire original interval. No restarted norm, field,
flow, global speed or moving-center certificate is supplied. This is the
local speed input for restarting the actual carrier argument.
-/

noncomputable section
namespace EulerLean.Patch.ShiftedLocalExteriorFieldBounds

open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem exists_local_physical_speed_at {ι : Type*} [Fintype ι] {T t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht₀T : t₀ < T)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (b : ι → Plane) (R : ℝ) {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)}
    (hS : IsOpen S) (hV : ContinuousOn V S)
    (hStart : ∀ i x, x ∈ Metric.closedBall (b i) R → (t₀, x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V (t, x)) :
    ∃ σ > 0, σ ≤ T - t₀ ∧ ∃ U ≥ 0,
      ∀ s ∈ Icc (0 : ℝ) σ, ∀ i x, x ∈ Metric.closedBall (b i) R → ‖u (t₀ + s) x‖ ≤ U := by
  let shift : ℝ × Plane → ℝ × Plane := fun p => (t₀ + p.1, p.2)
  have hshift : Continuous shift := (continuous_const.add continuous_fst).prodMk continuous_snd
  let S' := shift ⁻¹' S
  let W := V ∘ shift
  have hS' : IsOpen S' := hS.preimage hshift
  have hW : ContinuousOn W S' := hV.comp hshift.continuousOn (fun _ hp => hp)
  have hInitial (i : ι) (x : Plane) (hx : x ∈ Metric.closedBall (b i) R) : (0, x) ∈ S' := by
    simpa only [S', mem_preimage, shift, add_zero] using hStart i x hx
  obtain ⟨δ, hδ, _, Uv, hUv, hVbound⟩ :=
    LocalExteriorFieldBounds.exists_initial_slab b R hS' hW hInitial
  obtain ⟨_, Uc, hUc, _, _, _, _, _, hCluster, _⟩ :=
    TransportedClusterCanonicalRegularity.source_field_inputs (ht₀.1.trans ht₀T.le)
      ε hflow htransport h1 hTop
  refine ⟨min (T - t₀) δ, lt_min (sub_pos.mpr ht₀T) hδ, min_le_left _ _,
    Uc + Uv, add_nonneg hUc hUv, ?_⟩
  intro s hs i x hx
  have hsδ : s ∈ Icc (0 : ℝ) δ := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have ht : t₀ + s ∈ Icc (0 : ℝ) T := by
    refine ⟨add_nonneg ht₀.1 hs.1, ?_⟩
    have hh := hs.2.trans (min_le_left (T - t₀) δ)
    linarith only [hh]
  rw [hfield _ ht x]
  exact (norm_add_le _ _).trans (add_le_add (hCluster _ ht x) (hVbound s hsδ i x hx))

end EulerLean.Patch.ShiftedLocalExteriorFieldBounds
