import EulerLean.Patch.BootstrapGraphClearance
import EulerLean.Patch.BootstrapCommonGraphs

/-! Analytic graph production just beyond the current physical endpoint
from strict material clearances alone. The same fixed observer allowance
works for every original time up to the longer horizon. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGraphGeometryExtension
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry BootstrapRegimeComparison BootstrapSectionTimes Definition41 SourceEssentialSupport
open BootstrapMaterialRadius BootstrapStageNeighborhood BootstrapGraphClearance
open scoped ENNReal Topology

variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}

private theorem geometry {δ t:ℝ} (h3:3≤q) (ht:t∈Icc (0:ℝ) 1) (strict:Strict h δ n t) (m:Fin 2):
    ClosedNonselfExteriorEstimates.GeometryAt q L δ (1/8) N (canonicalTags h m) (allowance n) t (reference h m t):=by
  have he (k:ℕ) (i:Fin 4):=((on_unit h h3 m).2.2 k i).2.2 t ht
  have cen (k:ℕ) (i:Fin 4):TransportMoment.centroid (canonicalTags h m k i) t=centers h m k t i:=
    integral_congr_ae ((he k i).mono fun x hx=>congrArg (fun u:ℝ=>u • x) hx)
  have car {k:ℕ} {i:Fin 4} {z:Plane} {r:ℝ}
      (hs:essentialSupport (tags h m k i t)⊆Metric.ball z r):
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall z r → canonicalTags h m k i t y=0:=by
    have h₁:MemLp (tags h m k i t) 1 volume:=(TranslatedDiskLp.memLp _ _ 1).comp_measurePreserving
      ((h.evolution m).regularLagrangianFlow.inverse_at t ht).inverse_measurePreserving
    have hp:∀ᵐy∂(volume:Measure Plane),0≤tags h m k i t y:=Eventually.of_forall (fun x=>DiskDensity.density_nonneg _ _)
    filter_upwards [he k i,ae_zero_outside h₁.aestronglyMeasurable hp] with x hx hz out
    exact hx.trans (hz (fun hin=>out (Metric.ball_subset_closedBall (hs hin))))
  refine ⟨fun k _=>?_,fun k _=>?_,fun k hk i=>car (strict.macroSupport m k hk i),?_,?_⟩
  · unfold allowance;split <;> norm_num
  · unfold allowance;split <;> norm_num
  · intro k hk i j hj
    rw [cen,cen]
    exact (strict.separation m k hk i j (Finset.ne_of_mem_erase hj).symm).le
  · intro k hk i
    rw [cen]
    exact car (strict.coreSupport m k hk i)

private theorem near {δ:ℝ} (h3:3≤q) (hH:H∈Icc (0:ℝ) 1) (strict:Strict h δ n H):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,Strict h δ n t:=by
  let good:=fun (m:Fin 2) (k:Fin (N+1)) (i:Fin 4) (t:ℝ)=>
    radius h m k i (fun u=>reference h m u+(R L k:Plane)) t<δ*R L k ∧
    radius h m k i (fun u=>centers h m k u i) t<allowance n k*d q L k/32 ∧ ∀j:Fin 4,i≠j →
      allowance n k*d q L k<‖centers h m k t i-centers h m k t j‖
  have ev (m:Fin 2) (k:Fin (N+1)) (i:Fin 4):∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,good m k i t:=by
    have hk:k.val≤N:=Nat.le_of_lt_succ k.isLt
    have hm:=((macro_continuous h h3 m k i) H hH).eventually_lt continuousWithinAt_const
      ((support_ball_iff h h3 m k i _ hH).mp (strict.macroSupport m k hk i))
    have hc:=((core_continuous h h3 m k i) H hH).eventually_lt continuousWithinAt_const
      ((support_ball_iff h h3 m k i _ hH).mp (strict.coreSupport m k hk i))
    have hs (j:Fin 4):∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,i≠j → allowance n k*d q L k<‖centers h m k t i-centers h m k t j‖:=by
      by_cases ne:i=j
      · exact Eventually.of_forall (fun _ no=>False.elim (no ne))
      · exact (continuousWithinAt_const.eventually_lt (((center_continuous h h3 m k i).sub
          (center_continuous h h3 m k j)).norm H hH) (strict.separation m k hk i j ne)).mono fun _ hh _=>hh
    exact hm.and (hc.and (eventually_all.mpr hs))
  have all:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,∀(m:Fin 2)(k:Fin (N+1))(i:Fin 4),good m k i t:=
    eventually_all.mpr fun m=>eventually_all.mpr fun k=>eventually_all.mpr (ev m k)
  filter_upwards [all,self_mem_nhdsWithin] with t ht hunit
  have hit (m:Fin 2) (k:ℕ) (hk:k≤N) (i:Fin 4):=ht m ⟨k,Nat.lt_succ_of_le hk⟩ i
  exact ⟨fun m k hk i=>(support_ball_iff h h3 m k i _ hunit).mpr (hit m k hk i).1,
    fun m k hk i=>(support_ball_iff h h3 m k i _ hunit).mpr (hit m k hk i).2.1,
    fun m k hk i j ne=>(hit m k hk i).2.2 j ne⟩

theorem eventually_right {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) {q:ℝ} (h3:3≤q)
    {C:BootstrapRegimeGeometry.Constants} (hC:C.positive) (hcs:C.cstar=1/8)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ}{hq:1<q}{h:Pair q L N hq}{H:ℝ}{B:BootstrapRegimeComparison.Constants}{r:Reference},
    Regime C B r h H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H → H<1 →
      ∃U∈Ioc H (1:ℝ),∀T∈Ioc H U,∃G:Graphs n,BootstrapCoarserGraphHistory.Data h hκ K n T G:=by
  dsimp only
  let v:=BootstrapCommonGraphs.valid hκ hκmax
  filter_upwards [eventually_all (q:=q) (C:=C) h3 hC hcs hu hδ ha hk,
    BootstrapOriginalGraphProducer.eventually_from_geometry hκ v.2.2.2.2.2.2.2.1.1 h3 hC.1 hC.2.1.le
      (BootstrapCommonGraphs.producer hκ hκmax)] with L clearance physical
  intro N n hq h H B r hg hc hEnd
  have hH:=hg.2.2.choose_spec.2.1.1
  have old:=clearance hg hc
  obtain ⟨U,hU,post⟩:=right_interval hH.1 hEnd (near h3 hH (old H ⟨hH.1,le_rfl⟩))
  refine ⟨U,hU,?_⟩
  intro T hT
  have hT1:=hT.2.trans hU.2
  apply physical (fun _ _=>allowance n) (hH.1.trans_lt hT.1) hT1 (hc.resolve_left (by decide)).1.le (fun _ _ _ j=>if_pos j.isLt)
  intro m t ht
  apply geometry h3 ⟨ht.1,ht.2.trans hT1⟩ _ m
  rcases le_or_gt t H with hle|hp
  · exact old t ⟨ht.1,hle⟩
  · exact post t ⟨hp.le,ht.2.trans hT.2⟩

end EulerLean.Patch.BootstrapGraphGeometryExtension
