import EulerLean.Patch.BootstrapSourceBoxPhase
import EulerLean.Patch.BootstrapCoarserCharts
import EulerLean.Patch.BootstrapSectionRestriction
import EulerLean.Patch.BootstrapStageNeighborhood

/-! The same original real lifts through a finite contact and its right
neighborhood. The original physical zero fixes them even if earlier
regime witnesses were chosen separately at every horizon. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalPhaseAtSupremum
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapFiniteSections BootstrapStageNeighborhood
open BootstrapRegimeGeometry BootstrapRegimeComparison BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedLowerCoordinateC1
open LocalChart FullChartSmooth
open scoped Topology

variable {q L H:ℝ} {n N:ℕ} {hq:1<q} {h:Pair q L N hq}

def PhysicalCharts (h:Pair q L N hq) (n:ℕ) (H:ℝ):Prop:=
  ∀(j:Fin (n+1)) (m:Fin 2) t (_:t∈Icc (0:ℝ) H),∃a:ℝ,axes q L j (tags h m) t∈physicalDomain a

def OriginalBoxes (h:Pair q L N hq) (n:ℕ) (H:ℝ):Prop:=
  ∀(j:Fin (n+1)) (m:Fin 2) t (_:t∈Icc (0:ℝ) H),axes q L j (tags h m) t∈SourceQuietChartClosure.sourceBox

structure Lift (h:Pair q L N hq) (n:ℕ) (T:ℝ) (Φ:Phases n):Prop where
  phase : PhaseData h n Φ T
  parameters : ∀(j:Fin (n+1)) (m:Fin 2),ContinuousOn (actualParameters q L (tags h m) j (Φ j m)) (Icc (0:ℝ) T)

theorem from_charts {T:ℝ} (h3:3≤q) (hT:T∈Icc (0:ℝ) 1) (charts:PhysicalCharts h n T):
    ∃Φ:Phases n,Lift h n T Φ:=by
  have result (j:Fin (n+1)) (m:Fin 2):=BootstrapSourceBoxPhase.exists_path_on_charts hT.1 (axes q L j (tags h m))
    ((axes_continuous h h3 m j).mono (Icc_subset_Icc le_rfl hT.2)) (charts j m)
  choose Φ cv base recn params using result
  exact ⟨Φ,fun j m=>⟨cv j m,base j m,recn j m⟩,params⟩

theorem agrees {T:ℝ} {Φ:Phases n} (lift:Lift h n T Φ) (box:OriginalBoxes h n H) (hHT:H≤T)
    {S:ℝ} (hS:S∈Icc (0:ℝ) H) {Ψ:Phases n} (old:PhaseData h n Ψ S) (j:Fin (n+1)) (m:Fin 2):
    EqOn (Φ j m) (Ψ j m) (Icc (0:ℝ) S):=by
  let J:=Icc_subset_Icc (le_refl (0:ℝ)) (hS.2.trans hHT)
  have a:=lift.phase j m
  have b:=old j m
  exact BootstrapSourceBoxPhase.unique hS.1 (fun t ht=>box j m t ⟨ht.1,ht.2.trans hS.2⟩)
    (a.1.mono J) b.1 (a.2.1.trans b.2.1.symm) (fun t ht=>a.2.2 t (J ht)) b.2.2

theorem boxes_from_prefixes {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (h3:3≤q) (hH:H∈Ioc (0:ℝ) 1) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H)
    (old:∀t∈Ico (0:ℝ) H,Regime C B r h t):OriginalBoxes h n H:=by
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  intro j m
  have hj:j.val≤n:=Nat.le_of_lt_succ j.isLt
  have hjN:=hj.trans (hc.resolve_left (by decide)).1.le
  have past (t:ℝ) (ht:t∈Ico (0:ℝ) H):axes q L j (tags h m) t∈SourceQuietChartClosure.sourceBox:=by
    have st:inStage q L N j t C.hStar C.Rout (tags h) m .chart t:=
      (BootstrapSectionRestriction.inStage_prefix h h3 ht.1 unit ht.2.le m .chart le_rfl).mpr
        (BootstrapCoarserCharts.charts_on_prefix hc hj ht.2.le m)
    have geom:=(old t ht).2.2.choose_spec.2.1
    exact BootstrapChartMaterial.source_box_of_chart hu hδ ((geom.2.2 m j hjN t ⟨ht.1,le_rfl⟩).2.2.2.2.1 st).1
  intro t ht
  rcases ht.2.eq_or_lt with eq|lt
  · subst t
    exact (SourceQuietChartClosure.at_contact hH.1 hH.2 _ (axes_continuous h h3 m j) past).1
  · exact past t ⟨ht.1,lt⟩

theorem charts_right (h3:3≤q) (hH:H∈Icc (0:ℝ) 1) (hEnd:H<1) (box:OriginalBoxes h n H):
    ∃U∈Ioc H (1:ℝ),PhysicalCharts h n U:=by
  have current (j:Fin (n+1)) (m:Fin 2):=SourceQuietChartClosure.physical_anchor (box j m H ⟨hH.1,le_rfl⟩)
  have ev:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,∀(j:Fin (n+1)) (m:Fin 2),axes q L j (tags h m) t∈physicalDomain (current j m).choose:=
    eventually_all.mpr fun j=>eventually_all.mpr fun m=>((axes_continuous h h3 m j) H hH).eventually
      ((isOpen_physicalDomain _).mem_nhds (current j m).choose_spec)
  obtain ⟨U,hU,post⟩:=right_interval hH.1 hEnd ev
  refine ⟨U,hU,?_⟩
  intro j m t ht
  rcases le_or_gt t H with hle|hp
  · exact SourceQuietChartClosure.physical_anchor (box j m t ⟨ht.1,hle⟩)
  · exact ⟨_,post t ⟨hp.le,ht.2⟩ j m⟩

end EulerLean.Patch.BootstrapOriginalPhaseAtSupremum
