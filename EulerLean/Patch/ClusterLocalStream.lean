import EulerLean.Patch.LocalStreamTube
import EulerLean.Patch.CompactScalarRegularity
import EulerLean.Patch.ClusterSupportTube

/-!
# One actual smooth scalar stream near the separated physical patch tubes

The source gives an actual smooth divergence-free field near the closed
moving 2r tubes. Fixed-base radial primitives with time-only partitions
construct local streams near the closed r tubes. Genuine compact scalar
extensions, avoiding the other compact components, glue ONE global smooth
scalar whose spatial stream equals the ORIGINAL field on an open
neighborhood of those tubes. No regularity of moving bases, primitive
existence, or gradient identity is assumed. No assertion concerns the
cutoff field away from that neighborhood. The analytic application uses
internal radius r/2, leaving all source conclusions unchanged.
-/

noncomputable section
namespace EulerLean.Patch.ClusterLocalStream

open Set Filter Euler AdaptedTimeDerivative
open scoped Topology

/-- Compactness of the entire spatial section gives ONE open time
neighborhood before all its points. This supplies the genuine products
used by the source material-derivative estimates. -/
theorem exists_time_neighborhood {S : Set SpaceTime} (hS : IsOpen S) {t : ℝ}
    {K : Set Plane} (hK : IsCompact K) (hKS : ({t} : Set ℝ) ×ˢ K ⊆ S) :
    ∃ J : Set ℝ, IsOpen J ∧ t ∈ J ∧ J ×ˢ K ⊆ S := by
  obtain ⟨δ, hδ, hδS⟩ := (isCompact_singleton.prod hK).exists_thickening_subset_open hS hKS
  refine ⟨Metric.ball t δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  apply hδS
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(t, x), ⟨mem_singleton _, hx⟩, ?_⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist s t)] using
    (Metric.mem_ball.mp hs)

/-- Actual scalar extensions glue genuine local streams around disjoint
compact sets. Their supports avoid the other compact components, so the
sum agrees on open neighborhoods and preserves the full spatial jet. -/
theorem glue_disjoint_local_streams {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K G : ι → Set SpaceTime) (P : ι → SpaceTime → ℝ) (V : SpaceTime → Plane)
    (hK : ∀ i, IsCompact (K i)) (hG : ∀ i, IsOpen (G i))
    (hKG : ∀ i, K i ⊆ G i) (hdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hP : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (P i) (G i))
    (hstream : ∀ i p, p ∈ G i → perp (gradient (fun z => P i (p.1, z)) p.2) = V p) :
    ∃ (Q : SpaceTime → ℝ) (U : Set SpaceTime), ContDiff ℝ (⊤ : ℕ∞) Q ∧ IsOpen U ∧
      (∀ i, K i ⊆ U) ∧ ∀ p ∈ U, perp (gradient (fun z => Q (p.1, z)) p.2) = V p := by
  classical
  let O := fun i => G i ∩ (⋃ j ∈ Finset.univ.erase i, K j)ᶜ
  have hO (i : ι) : IsOpen (O i) := (hG i).inter
    ((Finset.univ.erase i).isCompact_biUnion (fun j _ => hK j)).isClosed.isOpen_compl
  have hKO (i : ι) : K i ⊆ O i := by
    intro p hp
    refine ⟨hKG i hp, ?_⟩
    intro hother
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp hother
    exact Set.disjoint_left.mp (hdisj i j (Finset.mem_erase.mp hj).1.symm) hp hpj
  have hext (i : ι) := CompactScalarRegularity.exists_extension (n := (⊤ : ℕ∞))
    (hK i) (hO i) (hKO i) ((hP i).mono (fun _ hp => hp.1))
  choose E N hE hcE hsE hN hKN hNO hEq _ using hext
  let W := fun i => N i ∩ (⋃ j ∈ Finset.univ.erase i, tsupport (E j))ᶜ
  have hW (i : ι) : IsOpen (W i) := (hN i).inter
    ((Finset.univ.erase i).isCompact_biUnion (fun j _ => hcE j)).isClosed.isOpen_compl
  have hKW (i : ι) : K i ⊆ W i := by
    intro p hp
    refine ⟨hKN i hp, ?_⟩
    intro hother
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp hother
    have hpOj := hsE j hpj
    exact hpOj.2 (mem_iUnion₂.mpr ⟨i,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩, hp⟩)
  let Q := fun p => ∑ i, E i p
  have hQE (i : ι) : EqOn Q (P i) (W i) := by
    intro p hp
    change (∑ j, E j p) = P i p
    rw [Finset.sum_eq_single i]
    · exact hEq i hp.1
    · intro j _ hji
      exact image_eq_zero_of_notMem_tsupport (fun h => hp.2
        (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, h⟩))
    · exact fun h => (h (Finset.mem_univ _)).elim
  refine ⟨Q, ⋃ i, W i, ContDiff.sum (fun i _ => hE i), isOpen_iUnion hW,
    fun i => (hKW i).trans (subset_iUnion W i), ?_⟩
  intro p hp
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
  have he : Q =ᶠ[𝓝 p] P i := by
    filter_upwards [(hW i).mem_nhds hpi] with q hq
    exact hQE i hq
  have hs : (fun z => Q (p.1, z)) =ᶠ[𝓝 p.2] fun z => P i (p.1, z) :=
    he.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  rw [hs.gradient_eq]
  exact hstream i p (hNO i hpi.1).1

/-- The complete local-stream bridge for the source geometry. The only
center regularity is actual AC, used through genuine continuity. ONE
actual global smooth scalar generates the original velocity near every
closed receiving r tube. The source field is only locally smooth on S. -/
theorem exists_cluster_stream {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {T r ell : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (_hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {V : SpaceTime → Plane} {S : Set SpaceTime} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1, z)) p.2).toLinearMap = 0)
    (hTube : ClusterSupportTube.tube b T (2 * r) ⊆ S) :
    ∃ (P : SpaceTime → ℝ) (U : Set SpaceTime), ContDiff ℝ (⊤ : ℕ∞) P ∧ IsOpen U ∧
      U ⊆ S ∧ ClusterSupportTube.tube b T r ⊆ U ∧
      ∀ p ∈ U, perp (gradient (fun z => P (p.1, z)) p.2) = V p := by
  have hlocal (i : ι) := LocalStreamTube.exists_local_stream hT hr
    (show ContinuousOn (b i) (Icc (0 : ℝ) T) by
      simpa only [uIcc_of_le hT] using (hb i).continuousOn) hS hV hdiv
    (fun t ht x hx => hTube (ClusterSupportTube.mem_tube b i ht hx))
  choose Pi Gi hGi hGiS hTubeGi hPi hStreamPi using hlocal
  let K := fun i => ClusterSupportTube.componentTube b i T r
  have hKi (i : ι) : IsCompact (K i) := ClusterSupportTube.isCompact_componentTube hT i (hb i)
  have hKiGi (i : ι) : K i ⊆ Gi i := by
    intro p hp
    have hm := (ClusterSupportTube.mem_componentTube_iff b i T r p).mp hp
    exact hTubeGi i p.1 hm.1 p.2 hm.2
  have hdisj (i j : ι) (hij : i ≠ j) : Disjoint (K i) (K j) :=
    ClusterSupportTube.disjoint_componentTubes (by linarith : 2 * r < ell) hsep hij
  obtain ⟨P, U, hP, hU, hKU, hPS⟩ := glue_disjoint_local_streams K Gi Pi V hKi hGi hKiGi hdisj hPi hStreamPi
  refine ⟨P, U ∩ S, hP, hU.inter hS, inter_subset_right, ?_, fun p hp => hPS p hp.1⟩
  intro p hp
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
  refine ⟨hKU i hpi, ?_⟩
  have hm := (ClusterSupportTube.mem_componentTube_iff b i T r p).mp hpi
  apply hTube
  exact ClusterSupportTube.mem_tube b i hm.1
    ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)) hm.2)

end EulerLean.Patch.ClusterLocalStream
