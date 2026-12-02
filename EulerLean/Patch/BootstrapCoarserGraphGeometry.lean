import EulerLean.Patch.BootstrapCoarserCharts
import EulerLean.Patch.BootstrapStageMaterial
import EulerLean.Patch.SourceChartPhysicalPairGapC1

/-! Physical disks for the relative graph comparison of Lemma 5.4.
Both histories use the same half-unit separation on the coarser charts.
All finer levels keep the clearance of their actual stage. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserGraphGeometry
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open TransportMoment HierarchySourceCurrentWeightedDefectC1 CanonicalSpatialRescaling
open scoped ENNReal
variable {q L H T t:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

def allowance (C:Constants) (h:Pair q L N hq) (H:ℝ) (n:ℕ) (mode:Fin 2) (t:ℝ) (j:ℕ) : ℝ :=
  if j<n then 1/2 else Lemma42StageGeometry.allowance C h H mode t j

theorem at_time (hg:Regime C B r h H) (hcs:C.cstar≤1/2) (hu:2*C.hStar≤1/16)
    (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T)
    (hT:T≤H) (ht:t∈Icc (0:ℝ) T) (mode:Fin 2) :
    ClosedNonselfExteriorEstimates.GeometryAt q L C.δloc C.cstar N (canonicalTags h mode)
      (allowance C h H n mode t) t (reference h mode t) := by
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hT⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have orig:=(BootstrapStageMaterial.geometry hg ha hk mode htH).2
  have hchart {j:ℕ} (hj:j<n) (hjN:j≤N) :
      (∀i l:Fin 4,i≠l→d q L j/2≤‖center (canonicalTags h mode j i t)-center (canonicalTags h mode j l t)‖) ∧
      ∀i:Fin 4,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (center (canonicalTags h mode j i t)) (d q L j*(C.cstar/32))→
          canonicalTags h mode j i t y=0 := by
    have hs:=BootstrapCoarserCharts.charts_on_prefix hc hj.le ht.2 mode
    have hb:=BootstrapChartMaterial.source_box_of_chart hu hδ
      ((hg.2.2.choose_spec.2.1.2.2 mode j hjN t htH).2.2.2.2.1 hs).1
    rw [←BootstrapChartMaterial.canonical_axes h hg.1 mode j ht1] at hb
    obtain ⟨_,_,hA,hU,hV,hξ,θ,hp⟩:=SourceQuietChartPaths.coordinates hb
    have hf:=on_unit h hg.1 mode
    have htop (i:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hf.1 (hf.2.2 j i).1 ((disk_properties h mode j i).1 ⊤) t ht1).1
    have hh:=SourceChartPhysicalPairGapC1.properties (d_pos q L j) (fun i=>canonicalTags h mode j i t)
      htop (fun _=>reference h mode t+(R L j:Plane)) (fun _=>C.δloc*R L j)
      (orig.coarse j hjN) hA hU hV hξ hp (BootstrapChartMaterial.normalized_chart_carrier hg mode hjN htH hs)
    exact ⟨hh.2.1,hh.2.2.1⟩
  refine ⟨?_,?_,orig.coarse,?_,?_⟩
  · intro j hj
    unfold allowance
    split <;> first | exact hcs | exact orig.lower j hj
  · intro j hj
    unfold allowance
    split <;> first | exact orig.upper j hj | norm_num
  · intro j hj i l hl
    by_cases hlow:j<n
    · simpa only [allowance,if_pos hlow,one_div,inv_mul_eq_div,TransportMoment.centroid,CorrectedEnergyStatic.center] using
        (hchart hlow hj).1 i l (Finset.ne_of_mem_erase hl).symm
    · simpa only [allowance,if_neg hlow] using orig.separation j hj i l hl
  · intro j hj i
    by_cases hlow:j<n
    · filter_upwards [(hchart hlow hj).2 i] with y hy hout
      apply hy
      intro hin
      apply hout
      apply Metric.closedBall_subset_closedBall _ hin
      simp only [allowance,if_pos hlow]
      nlinarith only [mul_le_mul_of_nonneg_left hcs (d_pos q L j).le]
    · simpa only [allowance,if_neg hlow] using orig.core j hj i

end EulerLean.Patch.BootstrapCoarserGraphGeometry
