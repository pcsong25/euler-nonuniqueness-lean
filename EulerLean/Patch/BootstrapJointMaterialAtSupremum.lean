import EulerLean.Patch.BootstrapOriginalGraphAtSupremum
import EulerLean.Patch.BootstrapOriginalPhaseAtSupremum
import EulerLean.Patch.BootstrapContinuousMaterialMaximum

/-! One physical family of real phases and Wiener graphs through a first
contact, with equality to all earlier active histories. If the contact is
before the unit endpoint, the whole family exists on a longer interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapJointMaterialAtSupremum
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry BootstrapRegimeComparison
open BootstrapSectionTimes Definition41 BootstrapCoarserGraphHistory BootstrapOriginalPhaseAtSupremum
open BootstrapStageNeighborhood HierarchyQuietSelectedLowerCoordinateC1
open scoped Topology

structure Paths {q L κ:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (hκ:0<κ) (K:Parameters)
    (B:BootstrapRegimeComparison.Constants) (n:ℕ) (H T:ℝ) (Φ:Phases n) (G:Graphs n):Prop where
  lift : Lift h n T Φ
  history : Data h hκ K n T G
  graphs : ∀t∈Icc (0:ℝ) T,GraphData B h n G t
  coordinate : ContinuousOn (coordinateMaximum q L B.κ B.Λ (tags h) n Φ G) (Icc (0:ℝ) T)
  oldPhase : ∀S∈Icc (0:ℝ) H,∀Ψ:Phases n,PhaseData h n Ψ S → ∀j m,EqOn (Φ j m) (Ψ j m) (Icc (0:ℝ) S)
  oldGraph : ∀t∈Icc (0:ℝ) H,∀F:Graphs n,GraphData B h n F t → ∀(j:Fin n)(i:Fin 4)(m:Fin 2),
    let v:=(t/tau q L j)/(eta q L j)^2
    G j i m v=F j i m v

theorem coordinate_eq {q L κ H T S t:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ} {K:Parameters}
    {B:BootstrapRegimeComparison.Constants} {Φ Ψ:Phases n} {G F:Graphs n}
    (p:Paths h hκ K B n H T Φ G) (hS:S∈Icc (0:ℝ) H) (ht:t∈Icc (0:ℝ) S)
    (phase:PhaseData h n Ψ S) (graph:GraphData B h n F t):
    coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t=coordinateMaximum q L B.κ B.Λ (tags h) n Ψ F t:=by
  have eq (j:Fin (n+1)) (m:Fin 2):Φ j m t=Ψ j m t:=p.oldPhase S hS Ψ phase j m ht
  have eg:=p.oldGraph t ⟨ht.1,ht.2.trans hS.2⟩ F graph
  simp only [coordinateMaximum,actualParameters,eq,eg]

private theorem on_time {q L κ H T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ} {K:Parameters}
    {B:BootstrapRegimeComparison.Constants} (h3:3≤q) (hB:B.admissible) (hw:B.κ=κ) (hl:B.Λ=K.Λ) (hCg:K.Cg≤B.Cg)
    (ht:T∈Icc (0:ℝ) 1) (hHT:H≤T) (box:OriginalBoxes h n H) (chart:PhysicalCharts h n T)
    (F:Graphs n) (hist:Data h hκ K n T F) (clock:∀j:Fin n,T/tau q L j≤K.τStar) (cap:∀j:Fin n,K.J*(eta q L j)^2≤1/1024):
    ∃Φ:Phases n,Paths h hκ K B n H T Φ F:=by
  obtain ⟨Φ,lift⟩:=from_charts h3 ht chart
  have small (t:ℝ) (ht:t≤T) (j:Fin n):=((div_le_div_iff_of_pos_right (tau_pos q L j)).mpr ht).trans (clock j)
  refine ⟨Φ,lift,hist,?_,?_,fun S hs Ψ old j m=>agrees lift box hHT hs old j m,?_⟩
  · intro t htime j i m
    obtain ⟨rep,summable,bound⟩:=BootstrapCoarserGraphIdentification.profile h3 hist htime (htime.2.trans ht.2) j (cap j) (small t htime.2 j) i m
    have cg:K.Cg≤2*B.Cg:=by linarith only [hCg,hB.2.2.2.2.1]
    simp only [hw,hl]
    exact ⟨rep,summable,bound.trans (mul_le_mul_of_nonneg_right cg (sq_nonneg _))⟩
  · rw [hw,hl]
    exact BootstrapContinuousMaterialMaximum.on_history h h3 ht.2 hist clock lift.parameters
  · intro t time G graph j i m
    have hT:=time.2.trans hHT
    exact BootstrapCoarserGraphIdentification.identify h3 hist ⟨time.1,hT⟩ (hT.trans ht.2) hw graph j (cap j) (small t hT j) i m

theorem eventually_paths {κ q:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (hC:C.positive) (hB:B.admissible) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hw:B.κ=κ) (hl:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ)
    (hgCap:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg):
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ} {r:Reference},
    H∈Ioc (0:ℝ) 1 → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H →
    (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Proposition45Parameters.conclusion (H:=t) C h) →
    (∃(Φ:Phases n)(G:Graphs n),Paths h hκ K B n H H Φ G) ∧
    (H<1 → ∃T∈Ioc H (1:ℝ),∃(Φ:Phases n)(G:Graphs n),Paths h hκ K B n H T Φ G):=by
  dsimp only
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have valid:=BootstrapCommonGraphs.valid hκ hκmax
  have τpos:0<K.τStar:=valid.2.2.2.2.2.2.2.2.1
  have hJ:=valid.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapOriginalGraphAtSupremum.eventually_physical hκ hκmax h3 C B hC hB hcs hu hδ ha hk hw hl hgCap,
    BootstrapCoarserGraphIdentification.eventually_cap h3 hJ] with L original cap
  intro N n hq h H r hH hc past
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have box:=boxes_from_prefixes h3 hH hu hδ hc (fun t ht=>(past t ht).1)
  obtain ⟨⟨F,closed⟩,future⟩:=original hH hc past
  have clocks (j:Fin n):H/tau q L j<K.τStar:=(closed.clocks j).trans_lt (half_lt_self τpos)
  constructor
  · obtain ⟨Φ,p⟩:=on_time h3 hB hw hl hgCap unit le_rfl box
      (fun j m t ht=>SourceQuietChartClosure.physical_anchor (box j m t ht)) F closed.history (fun j=>(clocks j).le) (fun j=>cap j)
    exact ⟨Φ,F,p⟩
  intro endLt
  obtain ⟨V,hV,disk⟩:=future endLt
  obtain ⟨P,hP,phase⟩:=charts_right h3 unit endLt box
  have ev:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,∀j:Fin n,t/tau q L j<K.τStar:=
    eventually_all.mpr fun j=>(continuous_id.div_const (tau q L j)).continuousWithinAt.eventually_lt
      continuousWithinAt_const (clocks j)
  obtain ⟨A,hA,ages⟩:=right_interval hH.1.le endLt ev
  let T:=min V (min P A)
  have tv:T≤V:=min_le_left ..
  have tp:T≤P:=(min_le_right V _).trans (min_le_left ..)
  have ta:T≤A:=(min_le_right V _).trans (min_le_right ..)
  have ht:H<T:=lt_min hV.1 (lt_min hP.1 hA.1)
  have t1:=tv.trans hV.2
  obtain ⟨G,physical⟩:=disk T ⟨ht,tv⟩
  obtain ⟨Φ,p⟩:=on_time h3 hB hw hl hgCap ⟨hH.1.le.trans ht.le,t1⟩ ht.le box
    (fun j m t time=>phase j m t ⟨time.1,time.2.trans tp⟩) G physical (fun j=>(ages T ⟨ht.le,ta⟩ j).le) (fun j=>cap j)
  exact ⟨T,⟨ht,t1⟩,Φ,G,p⟩

end EulerLean.Patch.BootstrapJointMaterialAtSupremum
