import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A fixed interior cylinder inside the original moving ball

Continuity of the actual center on the original closed time interval
supplies a neighborhood of every interior time where its displacement
is smaller than the genuine gap between two radii. The PRIMARY ball
inclusion then puts ONE fixed receiving ball inside the ORIGINAL moving
outer ball throughout one open time interval. The 2r/3r specialization
localizes actual moving-tube data for the selected-time adapted-rate
estimate on PDF pp.78--79; it does not change any source field or radius.

No future carrier, incoming cylinder, clamped center, time derivative,
field extension, rate or PDE hypothesis is used or concluded.
-/

namespace EulerLean.MovingBallInteriorCylinder
open Set Filter
open scoped Topology

theorem exists_cylinder {E : Type*} [PseudoMetricSpace E] {T t inner outer : ℝ}
    {b : ℝ → E} (hb : ContinuousOn b (Icc (0 : ℝ) T)) (ht : t ∈ Ioo (0 : ℝ) T)
    (hR : inner < outer) :
    ∃ I : Set ℝ, IsOpen I ∧ t ∈ I ∧ I ⊆ Ioo (0 : ℝ) T ∧
      I ×ˢ Metric.ball (b t) inner ⊆
        {p : ℝ × E | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) outer} := by
  have hc : ContinuousAt b t := (hb t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hn : ∀ᶠ s in 𝓝 t, dist (b t) (b s) < outer-inner :=
    (continuousAt_const.dist hc).eventually (gt_mem_nhds (by simpa only [dist_self] using sub_pos.mpr hR))
  obtain ⟨a,c,htI,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (isOpen_Ioo.mem_nhds ht) hn)
  refine ⟨Ioo a c,isOpen_Ioo,htI,fun s hs => (hI hs).1,?_⟩
  rintro ⟨s,x⟩ ⟨hs,hx⟩
  have hgap : dist (b t) (b s) < outer-inner := (hI hs).2
  have hball : inner+dist (b t) (b s) ≤ outer := by linarith
  exact ⟨(hI hs).1,Metric.ball_subset_ball' hball hx⟩

theorem exists_two_three {E : Type*} [PseudoMetricSpace E] {T t r : ℝ}
    {b : ℝ → E} (hb : ContinuousOn b (Icc (0 : ℝ) T)) (ht : t ∈ Ioo (0 : ℝ) T)
    (hr : 0 < r) :
    ∃ I : Set ℝ, IsOpen I ∧ t ∈ I ∧ I ⊆ Ioo (0 : ℝ) T ∧
      I ×ˢ Metric.ball (b t) (2*r) ⊆
        {p : ℝ × E | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) (3*r)} :=
  exists_cylinder hb ht (by linarith)

end EulerLean.MovingBallInteriorCylinder
