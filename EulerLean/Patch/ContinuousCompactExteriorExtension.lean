import EulerLean.Patch.CompactExteriorExtension

/-!
# Compact solenoidal exterior extension along continuous center paths

The centers need ONLY be continuous on the actual closed physical
interval, including a singleton interval. Their original compact tubes
are genuine continuous images of Icc times a closed spatial ball. The
existing fixed-base local streams never differentiate a moving center.
Actual disjoint compact-tube gluing and a genuine scalar cutoff give
one compact smooth stream and its actual global solenoidal field.

Agreement holds on an OPEN neighborhood of the closed r tubes, including
the FULL spacetime first jet. Global bounds and Lipschitz constants follow
from actual compact support. No center AC, flow, transport, support
improvement, prescribed stream or field-extension oracle is assumed.
-/

noncomputable section
namespace EulerLean.Patch.ContinuousCompactExteriorExtension

open Set Filter Euler AdaptedTimeDerivative
open scoped NNReal Topology

theorem isCompact_componentTube {ι : Type*} {b : ι → ℝ → Plane} {T R : ℝ} (i : ι)
    (hb : ContinuousOn (b i) (Icc (0 : ℝ) T)) :
    IsCompact (ClusterSupportTube.componentTube b i T R) := by
  have hc : ContinuousOn (fun p : ℝ × Plane => (p.1, b i p.1 + p.2))
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Plane) R) :=
    continuousOn_fst.prodMk ((hb.comp continuousOn_fst (fun _ hp => hp.1)).add continuousOn_snd)
  exact (isCompact_Icc.prod (isCompact_closedBall (0 : Plane) R)).image_of_continuousOn hc

theorem isCompact_tube {ι : Type*} [Finite ι] {b : ι → ℝ → Plane} {T R : ℝ}
    (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T)) :
    IsCompact (ClusterSupportTube.tube b T R) :=
  isCompact_iUnion fun i => isCompact_componentTube i (hb i)

/-- The actual local stream is constructed by fixed-base time gluing;
the continuous moving centers supply geometry and compactness only. -/
theorem exists_cluster_stream {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {T r ell : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (_hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {V : SpaceTime → Plane} {S : Set SpaceTime} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1, z)) p.2).toLinearMap = 0)
    (hTube : ClusterSupportTube.tube b T (2 * r) ⊆ S) :
    ∃ (P : SpaceTime → ℝ) (G : Set SpaceTime), ContDiff ℝ (⊤ : ℕ∞) P ∧ IsOpen G ∧
      G ⊆ S ∧ ClusterSupportTube.tube b T r ⊆ G ∧
      ∀ p ∈ G, perp (gradient (fun z => P (p.1, z)) p.2) = V p := by
  have hlocal (i : ι) := LocalStreamTube.exists_local_stream hT hr (hb i) hS hV hdiv
    (fun t ht x hx => hTube (ClusterSupportTube.mem_tube b i ht hx))
  choose Pi Gi hGi hGiS hTubeGi hPi hStreamPi using hlocal
  let K := fun i => ClusterSupportTube.componentTube b i T r
  have hKi (i : ι) : IsCompact (K i) := isCompact_componentTube i (hb i)
  have hKiGi (i : ι) : K i ⊆ Gi i := by
    intro p hp
    have hm := (ClusterSupportTube.mem_componentTube_iff b i T r p).mp hp
    exact hTubeGi i p.1 hm.1 p.2 hm.2
  have hdisj (i j : ι) (hij : i ≠ j) : Disjoint (K i) (K j) :=
    ClusterSupportTube.disjoint_componentTubes (by linarith : 2 * r < ell) hsep hij
  obtain ⟨P, G, hP, hG, hKG, hstream⟩ :=
    ClusterLocalStream.glue_disjoint_local_streams K Gi Pi V hKi hGi hKiGi hdisj hPi hStreamPi
  refine ⟨P, G ∩ S, hP, hG.inter hS, inter_subset_right, ?_, fun p hp => hstream p hp.1⟩
  intro p hp
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
  refine ⟨hKG i hpi, ?_⟩
  have hm := (ClusterSupportTube.mem_componentTube_iff b i T r p).mp hpi
  exact hTube (ClusterSupportTube.mem_tube b i hm.1
    (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r) hm.2))

/-- A genuine compact smooth exterior and FULL-jet agreement, under only
continuous-center geometry. All bounds are conclusions from compactness. -/
theorem exists_compact_exterior {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {T r ell : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {V : SpaceTime → Plane} {S : Set SpaceTime} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1, z)) p.2).toLinearMap = 0)
    (hTube : ClusterSupportTube.tube b T (2 * r) ⊆ S) :
    ∃ (Pe : SpaceTime → ℝ) (W : SpaceTime → Plane) (N : Set SpaceTime),
      ContDiff ℝ (⊤ : ℕ∞) Pe ∧ HasCompactSupport Pe ∧
      W = StreamTestDerivatives.streamTest Pe ∧
      ContDiff ℝ (⊤ : ℕ∞) W ∧ HasCompactSupport W ∧
      tsupport W ⊆ tsupport Pe ∧ tsupport Pe ⊆ S ∧
      IsOpen N ∧ ClusterSupportTube.tube b T r ⊆ N ∧ N ⊆ S ∧
      EqOn W V N ∧ EqOn (fderiv ℝ W) (fderiv ℝ V) N ∧
      (∀ p : SpaceTime,
        LinearMap.trace ℝ Plane (fderiv ℝ (fun z => W (p.1, z)) p.2).toLinearMap = 0) ∧
      ∃ U ≥ 0, ∃ L : ℝ≥0,
        (∀ p, ‖W p‖ ≤ U) ∧ (∀ p, ‖fderiv ℝ W p‖ ≤ L) ∧
        LipschitzWith L W ∧ ∀ t : ℝ, LipschitzWith L (fun x : Plane => W (t, x)) := by
  obtain ⟨P, G, hP, hG, hGS, hKG, hstream⟩ :=
    exists_cluster_stream hT hr hell hrl hb hsep hS hV hdiv hTube
  have hK : IsCompact (ClusterSupportTube.tube b T r) := isCompact_tube hb
  obtain ⟨Pe, N, hPe, hcPe, hPeG, hN, hKN, hNG, hEq, _⟩ :=
    CompactScalarRegularity.exists_extension hK hG hKG hP.contDiffOn
  let W := StreamTestDerivatives.streamTest Pe
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := StreamTestDerivatives.contDiff_streamTest hPe
  have hsupp : tsupport W ⊆ tsupport Pe :=
    StreamTestDerivatives.tsupport_streamTest_subset (hPe.differentiable (by simp))
  have hcW : HasCompactSupport W := hcPe.of_isClosed_subset (isClosed_tsupport W) hsupp
  have heq : EqOn W V N := by
    intro p hp
    have he : Pe =ᶠ[𝓝 p] P := by
      filter_upwards [hN.mem_nhds hp] with q hq
      exact hEq hq
    have heSlice : (fun z : Plane => Pe (p.1, z)) =ᶠ[𝓝 p.2] fun z => P (p.1, z) :=
      he.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
    change perp (gradient (fun z : Plane => Pe (p.1, z)) p.2) = V p
    rw [heSlice.gradient_eq]
    exact hstream p (hNG hp)
  have hjet : EqOn (fderiv ℝ W) (fderiv ℝ V) N := by
    intro p hp
    have he : W =ᶠ[𝓝 p] V := by
      filter_upwards [hN.mem_nhds hp] with q hq
      exact heq hq
    exact he.fderiv_eq
  refine ⟨Pe, W, N, hPe, hcPe, rfl, hW, hcW, hsupp, hPeG.trans hGS,
    hN, hKN, hNG.trans hGS, heq, hjet, ?_, CompactExteriorExtension.global_bounds hW hcW⟩
  intro p
  exact ConvectionIntegration.trace_fderiv_streamTest
    (hPe.comp (contDiff_const.prodMk contDiff_id)) p.2

end EulerLean.Patch.ContinuousCompactExteriorExtension
