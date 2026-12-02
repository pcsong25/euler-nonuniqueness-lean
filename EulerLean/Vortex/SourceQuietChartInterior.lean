import EulerLean.Vortex.SourceQuietChartClosure
import EulerLean.Patch.SourceShapePathRegularity

/-!
# Genuine interior room for strict source-chart witnesses

Source pp.12,33--35. A literal inverse-chart witness with strict source
bounds has a real open neighborhood inside the rotation-saturated box.
The neighborhood uses the SAME witness's open positive-C/right-half-plane
physical chart and its actual local inverse. Global cutoff bounds alone
are never used to infer a branch, a phase path or quiet nonexit.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceQuietChartInterior
open Set Filter FullChartSmooth SourceQuietChartClosure
open scoped Topology

theorem inverse_mem_interior (p:Parameters)
    (hA:|p.1.1-1|<1/16) (hU:|p.1.2.1|<1/16) (hV:|p.1.2.2|<1/16)
    (hξ:‖p.2.2‖<1/16):inverseTuple p∈interior sourceBox:=by
  let P:Set Parameters:=
    (Ioo (15/16:ℝ) (17/16) ×ˢ (Ioo (-1/16:ℝ) (1/16) ×ˢ Ioo (-1/16:ℝ) (1/16))) ×ˢ
      (univ ×ˢ Metric.ball (0:Plane) (1/16))
  have hP:IsOpen P:=(isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).prod
    (isOpen_univ.prod Metric.isOpen_ball)
  have hp:p∈P:=by
    refine ⟨⟨?_,?_,?_⟩,mem_univ _,?_⟩
    · have hh:=abs_lt.mp hA
      constructor <;> linarith only [hh.1,hh.2]
    · simpa only [mem_Ioo,neg_div] using abs_lt.mp hU
    · simpa only [mem_Ioo,neg_div] using abs_lt.mp hV
    · simpa only [Metric.mem_ball,dist_zero_right] using hξ
  have hPS:∀q∈P,q.1∈smallSaddleBox ∧ ‖q.2.2‖≤1/16:=by
    intro q hq
    exact ⟨⟨⟨hq.1.1.1.le,hq.1.1.2.le⟩,
      ⟨hq.1.2.1.1.le,hq.1.2.1.2.le⟩,⟨hq.1.2.2.1.le,hq.1.2.2.2.le⟩⟩,
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hq.2.2).le)⟩
  have hParam:=LocalChart.source_box_mem_parameterDomain p.2.1 p (hPS p hp).1
    (by simpa only [sub_self,abs_zero] using (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ)≤8)))
  let W:=LocalChart.physicalDomain p.2.1 ∩ ForwardChart.forward p.2.1 ⁻¹' P
  have hW:IsOpen W:=(LocalChart.contDiffOn_forward_physicalDomain p.2.1).continuousOn.isOpen_inter_preimage
    (LocalChart.isOpen_physicalDomain p.2.1) hP
  have hPoint:inverseTuple p∈W:=by
    refine ⟨LocalChart.inverseTuple_mem_physicalDomain p.2.1 p hParam,?_⟩
    change ForwardChart.forward p.2.1 (inverseTuple p)∈P
    rw [LocalChart.forward_inverseTuple_of_parameterDomain p.2.1 p hParam]
    exact hp
  have hSubset:W⊆sourceBox:=by
    intro x hx
    refine ⟨ForwardChart.forward p.2.1 x,(hPS _ hx.2).1,(hPS _ hx.2).2,?_⟩
    exact (LocalChart.inverseTuple_forward p.2.1 x hx.1).symm
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hW.mem_nhds hPoint) hSubset)

/-- The ACTUAL witness is retained while the strict coordinates are read
from the literal angle-free formulas, not from auxiliary cutoff bounds. -/
theorem mem_interior {x:AxesOffset} (hx:x∈sourceBox)
    (hA:|Intrinsic.A x.1.1 x.1.2-1|<1/16)
    (hU:|ActualSaddle.U x.1.1 x.1.2|<1/16)
    (hV:|ActualSaddle.V x.1.1 x.1.2|<1/16) (hξ:‖x.2‖<1/16):
    x∈interior sourceBox:=by
  obtain ⟨p,hp,_,rfl⟩:=hx
  have hh:=EulerLean.Patch.SourceShapePathRegularity.coordinates_eq p hp rfl
  rw [hh.1] at hA
  rw [hh.2.1] at hU
  rw [hh.2.2] at hV
  exact inverse_mem_interior p hA hU hV hξ

end EulerLean.Vortex.SourceQuietChartInterior
