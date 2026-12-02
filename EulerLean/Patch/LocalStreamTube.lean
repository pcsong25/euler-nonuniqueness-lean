import EulerLean.Foundation.FiniteSmoothTimePartition
import EulerLean.Patch.LocalStreamTimeGluing
import Mathlib.Topology.MetricSpace.Thickening

/-!
# An actual local stream around a continuously moving closed tube

The field is smooth and spatially divergence free only on the provided
open neighborhood of the CLOSED moving 2r tube. Compact spatial balls
and continuity of the actual center give genuine fixed-base time boxes.
A finite smooth time partition glues their actual radial primitives.
The resulting scalar is jointly C-infinity near the closed r tube.
The center is only continuous; it is never differentiated or used as a
smooth radial base. The source application uses internal radius r/2.
-/

noncomputable section
namespace EulerLean.Patch.LocalStreamTube

open Set Filter Metric Euler AdaptedTimeDerivative
open scoped Topology

theorem exists_local_stream {V : SpaceTime → Plane} {b : ℝ → Plane} {T r : ℝ}
    (_hT : 0 ≤ T) (hr : 0 < r) (hb : ContinuousOn b (Icc (0 : ℝ) T))
    {S : Set SpaceTime} (hS : IsOpen S) (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1, z)) p.2).toLinearMap = 0)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (b t) (2 * r), (t, x) ∈ S) :
    ∃ (P : SpaceTime → ℝ) (G : Set SpaceTime), IsOpen G ∧ G ⊆ S ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (b t) r, (t, x) ∈ G) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P G ∧
      ∀ p ∈ G, perp (gradient (fun z => P (p.1, z)) p.2) = V p := by
  classical
  let K := Icc (0 : ℝ) T
  have hlocal (a : K) : ∃ I : Set ℝ, IsOpen I ∧ (a : ℝ) ∈ I ∧
      I ×ˢ ball (b a) (3 * r / 2) ⊆ S ∧
      ∀ t ∈ K, t ∈ I → dist (b t) (b a) < r / 4 := by
    let L : Set SpaceTime := ({(a : ℝ)} : Set ℝ) ×ˢ closedBall (b a) (3 * r / 2)
    have hL : IsCompact L := isCompact_singleton.prod (isCompact_closedBall _ _)
    have hLS : L ⊆ S := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hta : t = a := mem_singleton_iff.mp ht
      subst t
      exact hTube a a.property x ((closedBall_subset_closedBall (by linarith : 3 * r / 2 ≤ 2 * r)) hx)
    obtain ⟨δ, hδ, hδS⟩ := hL.exists_thickening_subset_open hS hLS
    obtain ⟨ε, hε, hεb⟩ := Metric.continuousWithinAt_iff.mp (hb a a.property) (r / 4) (by positivity)
    refine ⟨ball (a : ℝ) (min δ ε), isOpen_ball, mem_ball_self (lt_min hδ hε), ?_, ?_⟩
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      apply hδS
      apply Metric.mem_thickening_iff.mpr
      refine ⟨((a : ℝ), x), ⟨mem_singleton _, ball_subset_closedBall hx⟩, ?_⟩
      simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist t (a : ℝ))] using
        (ht.trans_le (min_le_left δ ε))
    · intro t ht htI
      exact hεb ht (htI.trans_le (min_le_right δ ε))
  choose I hI haI hIS hclose using hlocal
  obtain ⟨s, χ, U, hU, hKU, hχ, _, hsum⟩ :=
    FiniteSmoothTimePartition.exists_partition (K := K) isCompact_Icc I hI haI
  let bases : K → Plane := fun a => b a
  let radii : K → ℝ := fun _ => 3 * r / 2
  let D := LocalStreamTimeGluing.domain s χ I bases radii
  let G := (D ∩ (U ×ˢ (univ : Set Plane))) ∩ S
  let P := LocalStreamTimeGluing.primitive s χ bases V
  have hrad (a : K) (_ha : a ∈ s) : 0 < radii a := by dsimp only [radii]; positivity
  have hVa (a : K) (_ha : a ∈ s) :
      ContDiffOn ℝ (⊤ : ℕ∞) V (I a ×ˢ ball (bases a) (radii a)) := hV.mono (hIS a)
  have hdiva (a : K) (_ha : a ∈ s) (t : ℝ) (ht : t ∈ I a) (x : Plane)
      (hx : x ∈ ball (bases a) (radii a)) :
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (t, z)) x).toLinearMap = 0 :=
    hdiv (t, x) (hIS a ⟨ht, hx⟩)
  have hDG : IsOpen D := LocalStreamTimeGluing.isOpen_domain s χ I bases radii (fun a _ => hI a)
  have hPG : ContDiffOn ℝ (⊤ : ℕ∞) P G :=
    (LocalStreamTimeGluing.contDiffOn_primitive s χ I bases radii (fun a ha => (hχ a ha).1)
      (fun a _ => hI a) hrad hVa).mono (fun _ hp => hp.1.1)
  refine ⟨P, G, (hDG.inter (hU.prod isOpen_univ)).inter hS,
    fun _ hp => hp.2, ?_, hPG, ?_⟩
  · intro t ht x hx
    have htxD : (t, x) ∈ D := by
      intro a ha
      by_cases hzero : t ∉ tsupport (χ a)
      · exact Or.inl hzero
      · have hta : t ∈ I a := (hχ a ha).2.2 (not_not.mp hzero)
        refine Or.inr ⟨hta, ?_⟩
        change dist x (b a) < 3 * r / 2
        have hc := hclose a t ht hta
        have hd := dist_triangle x (b t) (b a)
        have hxr : dist x (b t) ≤ r := hx
        linarith
    exact ⟨⟨htxD, hKU ht, mem_univ _⟩,
      hTube t ht x ((closedBall_subset_closedBall (by linarith : r ≤ 2 * r)) hx)⟩
  · intro p hp
    exact LocalStreamTimeGluing.perp_gradient_primitive s χ I bases radii
      (fun a ha => (hχ a ha).1) (fun a _ => hI a) hrad hVa hdiva hp.1.1 (hsum p.1 hp.1.2.1)

end EulerLean.Patch.LocalStreamTube
