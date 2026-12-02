import EulerLean.Patch.BootstrapFiniteInitialAction
import EulerLean.Patch.BootstrapChartInteriorContact
import EulerLean.Patch.BootstrapRotationOnChartContact
import EulerLean.Patch.BootstrapInitialRegime

/-! The original quiet and ordinary chart guards immediately after physical
time zero. The initial action bound comes from the Euler derivative and
the rotation integral from a genuinely separated physical neighborhood. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialChartNeighborhood
open Set Filter MeasureTheory Euler Vortex Scales BootstrapRegimeGeometry BootstrapFinitePair
open Definition41 BootstrapSectionTimes BootstrapInitialSections BootstrapStageNeighborhood
open HierarchySourceCurrentWeightedDefectC1
open private monitors from EulerLean.Patch.BootstrapChartInteriorContact
open private old_geometry from EulerLean.Patch.BootstrapRotationOnChartContact
open scoped Topology

theorem near_of_prefix {P:ℝ→Prop} {T:ℝ} (hT:0<T) (all:∀t∈Icc (0:ℝ) T,P t):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,P t:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with t ht htT
  exact all t ⟨ht.1,htT.le⟩

theorem stage_zero {q L B ψ hStar Rout:ℝ} {N n:ℕ} {hq:1<q} {v:VortexState} {h:Pair q L N hq}
    (hp:Prepared h B v ψ) (h3:3≤q) (hh:0<hStar) (m:Fin 2) (hm:m=0 ∨ n<N):
    inStage q L N n 0 hStar Rout (tags h) m .chart 0:=by
  rcases hm with h|hn
  · exact Or.inl h
  · refine Or.inr ⟨hn,?_⟩
    intro te hit
    rw [(ordinary hp h3 hh hn).1] at hit
    contradiction

theorem near_chart {q L ψ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants}
    {B:BootstrapRegimeComparison.Constants} {r:Reference} (reg:Regime C B r h 0)
    (prep:Prepared h C.BRef (r.orbit r.Ta) ψ) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hL:0≤L) (hrot:1≤C.Crot)
    (width:∀j:ℕ,C.BRef*ReferenceBox.width q L j<min (1/16) C.hStar) (small:eta q L n≤1)
    (actionSeed:BootstrapFiniteInitialAction.Bounds C h) (m:Fin 2) (hn:n≤N) (hm:m=0 ∨ n<N)
    (quiet:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,m=0 → |unstable q L n (tags h m) t|≤C.BRef*ReferenceBox.width q L n):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,
      Patches C h m n .chart ((C.cstar/32)*d q L n) t ∧ ChartBounds C h m n t:=by
  have pos:=reg.2.1.1
  obtain ⟨_,_,hh,hδ,hcs,_,_,_,_,_,_,hv,hCA,hχ,hW,_⟩:=pos
  have st:=stage_zero (Rout:=C.Rout) prep reg.1 hh m hm
  have at0:(0:ℝ)∈Icc 0 0:=⟨le_rfl,le_rfl⟩
  have unit:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have row:=reg.2.2.choose_spec.2.1.2.2 m n hn 0 at0
  have core:=row.2.2.2.1 (Or.inl st)
  have patch:=patches_near reg hL m hn at0 .chart (zero_lt_one.trans_le hrot)
    (fun i=>⟨by simpa only [zero_div,Constants.patchAllowance] using (BootstrapInitialPatches.quantity h m n i small).trans hrot,core i⟩)
  obtain ⟨u,ub,axes0⟩:=BootstrapInitialChart.prepared_axes prep reg.1 m hn hm
  have hw:=ub.trans_lt (width n)
  have coords:=BootstrapInitialChart.coordinates (hw.le.trans (min_le_left ..)) axes0
  have u0:unstable q L n (tags h m) 0=u:=coords.2.1.trans
    (congrArg (fun a:FullChartSmooth.Parameters=>a.1.2.1) coords.2.2.2.1)
  have v0:stable q L n (tags h m) 0=0:=coords.2.2.1.trans
    (congrArg (fun a:FullChartSmooth.Parameters=>a.1.2.2) coords.2.2.2.1)
  have a0:action q L n (tags h m) 0=1:=congrArg (fun a:FullChartSmooth.Parameters=>a.1.1) coords.2.2.2.1
  have x0:offset q L n (tags h m) 0=0:=congrArg (fun a:FullChartSmooth.Parameters=>a.2.2) coords.2.2.2.1
  have box:=BootstrapChartMaterial.source_box_of_chart hu hd (row.2.2.2.2.1 st).1
  have strict:BootstrapStrictChartCoordinates.Bounds C h m n 0:=by
    simp only [BootstrapStrictChartCoordinates.Bounds,u0,v0,a0,x0,sub_self,abs_zero,norm_zero]
    exact ⟨by linarith only [hw.trans_le (min_le_right (1/16) C.hStar),hh],(half_pos hδ).le,(half_pos hδ).le,(half_pos hδ).le⟩
  have interior:=BootstrapChartInteriorContact.near reg.1 reg.2.1.1 hu hd m n unit box strict
  have old:=old_geometry reg hd ha hk m hn at0 st
  let g:=C.cstar*d q L n/2
  have hg:0<g:=half_pos (mul_pos hcs (d_pos q L n))
  obtain ⟨U,hU,rotation⟩:=BootstrapPhysicalRotationGuard.on_right h reg.1 m n (H:=0) le_rfl zero_lt_one hg hW
    (by simpa using old.1) (by simpa only [Icc_self,mem_singleton_iff,forall_eq,show 2*g=C.cstar*d q L n by dsimp [g];ring] using old.2) (by simp [hW.le])
  obtain ⟨A,hA,action⟩:=actionSeed
  have act:=near_of_prefix hA.1 (action m n hn hm).2.1
  have rt:=near_of_prefix hU.1 rotation
  let b:=ReferenceBox.width q L n
  let ξ:=2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)
  have hb:0<b:=add_pos_of_pos_of_nonneg (mul_pos (tau_pos q L n) (Real.rpow_pos_of_pos (h_pos L) _)) (sq_nonneg _)
  have hξ:0<ξ:=by dsimp [ξ];positivity [h_pos L,R_pos L n]
  obtain ⟨_,cv,_,cx⟩:=monitors h reg.1 m n
  have stablePos:|stable q L n (tags h m) 0|<2*C.CV*b:=by rw [v0,abs_zero];positivity
  have offsetPos:‖offset q L n (tags h m) 0‖<ξ:=by rwa [x0,norm_zero]
  filter_upwards [patch,interior,(cv 0 unit).eventually_lt continuousWithinAt_const stablePos,
    (cx 0 unit).eventually_lt continuousWithinAt_const offsetPos,act,rt,quiet,self_mem_nhdsWithin] with t pt ci sv sx ac ro qu time
  have hb':0≤(Scales.h L)^beta q+(eta q L n)^2/tau q L n:=
    add_nonneg (Real.rpow_nonneg (h_pos L).le _) (div_nonneg (sq_nonneg _) (tau_pos q L n).le)
  have coef:C.CA-1≤2*C.CA:=by linarith only [hCA]
  refine ⟨pt,ci,sv.le,ac.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef hb') time.1),
    sx.le,qu,ro.1,ro.2.le⟩

end EulerLean.Patch.BootstrapInitialChartNeighborhood
