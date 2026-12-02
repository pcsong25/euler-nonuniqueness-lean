import EulerLean.Foundation.Plane
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A genuine fixed initial cylinder inside one existing open matching tube

Compactness of the original initial closed spatial ball and openness of
ONE already selected matching region produce a positive fixed physical
time cylinder. The exact R/8 center range and R/4 local ball fit in the
fixed R/2 spatial region. No moving center derivative, stream, field jet,
flow, contour or uniform time bound is assumed. This is the local source
geometry for PDF pp.82--87, before selecting an analytic candidate.
-/

noncomputable section
namespace EulerLean.Patch.FixedInitialTubeGeometryC0
open Set Metric

theorem exists_cylinder {T R:ℝ} (hT:0<T) (hR:0<R) {b:Plane}
    {O:Set (ℝ×Plane)} (hO:IsOpen O)
    (hZero:∀x∈closedBall b R,((0:ℝ),x)∈O):
    ∃τ>0,τ≤T ∧ ∀t∈Icc (0:ℝ) τ,∀x∈closedBall b (3*R/4),(t,x)∈O := by
  let K:=({(0:ℝ)}:Set ℝ) ×ˢ closedBall b (3*R/4)
  have hK:IsCompact K:=isCompact_singleton.prod (isCompact_closedBall _ _)
  have hKO:K⊆O:=by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have ht0:t=0:=mem_singleton_iff.mp ht
    subst t
    exact hZero x ((closedBall_subset_closedBall (by linarith:3*R/4≤R)) hx)
  obtain ⟨δ,hδ,hδO⟩:=hK.exists_thickening_subset_open hO hKO
  let τ:=min T (δ/2)
  have hτ:0<τ:=lt_min hT (by positivity)
  have hτδ:τ<δ:=(min_le_right T (δ/2)).trans_lt (by linarith)
  refine ⟨τ,hτ,min_le_left _ _,?_⟩
  intro t ht x hx
  apply hδO
  apply mem_thickening_iff.mpr
  refine ⟨((0:ℝ),x),⟨mem_singleton _,hx⟩,?_⟩
  change max (dist t (0:ℝ)) (dist x x)<δ
  simpa only [dist_self,max_eq_left (dist_nonneg : 0≤dist t (0:ℝ)),
    Real.dist_eq,sub_zero,abs_of_nonneg ht.1,max_eq_left ht.1] using ht.2.trans_lt hτδ

theorem local_balls {R:ℝ} (hR:0<R) (b:Plane):
    0<R/8 ∧ 0<R/4 ∧
      (∀c∈closedBall b (R/8),closedBall c (R/4)⊆ball b (R/2)) ∧
      ball b (R/2)⊆closedBall b (3*R/4) := by
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro c hc x hx
    change dist x b<R/2
    have hxc:dist x c≤R/4:=hx
    have hcb:dist c b≤R/8:=hc
    have hd:=dist_triangle x c b
    linarith
  · intro x hx
    change dist x b≤3*R/4
    have hxb:dist x b<R/2:=hx
    linarith

end EulerLean.Patch.FixedInitialTubeGeometryC0
