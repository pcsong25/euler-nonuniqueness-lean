import EulerLean.Patch.BootstrapStageNeighborhood
import EulerLean.Patch.BootstrapCoarserCharts

/-! Genuine extension of every supplied real chart lift across a stopped
physical endpoint. A local forward chart is centered at the old real
phase at that endpoint, and the old path is preserved at every prior time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapRetainedPhaseExtension
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapFiniteSections
open BootstrapRegimeGeometry BootstrapRegimeComparison BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedLowerCoordinateC1
open FullChartSmooth ForwardChart LocalChart BootstrapStageNeighborhood
open scoped Topology

variable {q L H:ℝ} {n N:ℕ} {hq:1<q} {h:Pair q L N hq}

private def extend (h:Pair q L N hq) (Φ:Phases n) (H:ℝ):Phases n:=
  fun j m t=>if t≤H then Φ j m t else
    (forward (Φ j m H) (axes q L j (tags h m) t)).2.1

theorem on_right {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hEnd:H<1) (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H)
    (Φ:Phases n) (old:PhaseData h n Φ H):
    ∃U∈Ioc H (1:ℝ),∃Ψ:Phases n,PhaseData h n Ψ U ∧
      (∀j m,EqOn (Ψ j m) (Φ j m) (Iic H)) ∧
      ∀j m t,t∈Icc H U → Ψ j m t=(forward (Φ j m H) (axes q L j (tags h m) t)).2.1:=by
  have hH:=hg.2.2.choose_spec.2.1.1
  let γ:=fun (j:Fin (n+1)) (m:Fin 2)=>axes q L j (tags h m)
  let p:=fun (j:Fin (n+1)) (m:Fin 2)=>actualParameters q L (tags h m) j (Φ j m) H
  have ho:H∈Icc (0:ℝ) H:=⟨hH.1,le_rfl⟩
  have hab (j:Fin (n+1)) (m:Fin 2):(p j m).1∈smallSaddleBox:=
    ((BootstrapCoarserCharts.chart_rows hg hu hδ le_rfl hc old j) H ho m).2.1
  have Targ (j:Fin (n+1)) (m:Fin 2):p j m∈parameterDomain (Φ j m H):=
    source_box_mem_parameterDomain _ _ (hab j m) (by change |Φ j m H-Φ j m H|≤Real.pi/8;simp;positivity)
  have hReconstruct (j:Fin (n+1)) (m:Fin 2):γ j m H=inverseTuple (p j m):=(old j m).2.2 H ho
  have val (j:Fin (n+1)) (m:Fin 2):(forward (Φ j m H) (γ j m H)).2.1=Φ j m H:=by
    rw [hReconstruct j m,forward_inverseTuple_of_parameterDomain _ _ (Targ j m)]
    rfl
  have near:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,∀(j:Fin (n+1)) (m:Fin 2),γ j m t∈physicalDomain (Φ j m H):=
    eventually_all.mpr fun j=>eventually_all.mpr fun m=>
      ((axes_continuous h hg.1 m j) H hH).eventually ((isOpen_physicalDomain _).mem_nhds
        (by change γ j m H∈physicalDomain (Φ j m H);rw [hReconstruct j m];exact inverseTuple_mem_physicalDomain _ _ (Targ j m)))
  obtain ⟨U,hU,localChart⟩:=right_interval hH.1 hEnd near
  let Ψ:=extend h Φ H
  have left (j:Fin (n+1)) (m:Fin 2):EqOn (Ψ j m) (Φ j m) (Iic H):=fun t ht=>if_pos ht
  have right (j:Fin (n+1)) (m:Fin 2) (t:ℝ) (ht:t∈Icc H U):
      Ψ j m t=(forward (Φ j m H) (γ j m t)).2.1:=by
    rcases ht.1.eq_or_lt with eq|lt
    · subst t
      exact (left j m (mem_Iic.mpr (le_refl H))).trans (val j m).symm
    · exact if_neg lt.not_ge
  refine ⟨U,hU,Ψ,?_,left,right⟩
  intro j m
  have hrec:=old j m
  have lo:ContinuousOn (Ψ j m) (Icc (0:ℝ) H):=hrec.1.congr fun t ht=>left j m ht.2
  have hi:ContinuousOn (Ψ j m) (Icc H U):=by
    have hmap:MapsTo (γ j m) (Icc H U) (physicalDomain (Φ j m H)):=fun t ht=>localChart t ht j m
    have hc:=((contDiffOn_forward_physicalDomain _).continuousOn.comp ((axes_continuous h hg.1 m j).mono
      (Icc_subset_Icc hH.1 hU.2)) hmap).snd.fst
    exact hc.congr (right j m)
  refine ⟨?_,(left j m (mem_Iic.mpr hH.1)).trans hrec.2.1,?_⟩
  · rw [←Icc_union_Icc_eq_Icc hH.1 hU.1.le]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨lo,hi⟩
  intro t ht
  by_cases hle:t≤H
  · exact (hrec.2.2 t ⟨ht.1,hle⟩).trans (by
      unfold actualParameters
      rw [left j m hle])
  · have hI:t∈Icc H U:=⟨(lt_of_not_ge hle).le,ht.2⟩
    have inv:inverseTuple (forward (Φ j m H) (γ j m t))=γ j m t:=
      inverseTuple_forward _ _ (localChart t hI j m)
    calc
      _ = inverseTuple (forward (Φ j m H) (γ j m t)) := inv.symm
      _ = inverseTuple (actualParameters q L (tags h m) j (Ψ j m) t):=by
        unfold actualParameters
        rw [right j m t hI]
        rfl

end EulerLean.Patch.BootstrapRetainedPhaseExtension
