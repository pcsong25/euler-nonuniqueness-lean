import EulerLean.Patch.BootstrapGraphGeometryExtension
import EulerLean.Patch.BootstrapContinuedParameters
import EulerLean.Patch.BootstrapContinuousMaterialMaximum

/-! The original Section 7 disk histories and exactly retained physical
phase values continue all the material coordinates needed by the Section 4.6
comparison on a genuinely longer interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapRetainedGraphExtension
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry
open BootstrapRegimeComparison BootstrapSectionTimes Definition41 BootstrapCoarserGraphHistory
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapStageNeighborhood
open scoped Topology

structure Continuation {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (n:ℕ) (te H U:ℝ) (Φ:Phases n) (G:Graphs n) (Ψ:Phases n) (F:Graphs n):Prop where
  phase : PhaseData h n Ψ U
  keepPhase : ∀j m,EqOn (Ψ j m) (Φ j m) (Iic H)
  parameters : ∀(j:Fin (n+1)) (m:Fin 2),ContinuousOn (actualParameters q L (tags h m) j (Ψ j m)) (Icc (0:ℝ) U)
  material : ∀t∈Icc (0:ℝ) U,GraphData B h n F t
  keepGraph : ∀t∈Icc te H,∀(j:Fin n) (i:Fin 4) (m:Fin 2),
    let v:=(t/tau q L j)/(eta q L j)^2
    F j i m v=G j i m v
  maximum_continuous : ContinuousOn (coordinateMaximum q L B.κ B.Λ (tags h) n Ψ F) (Icc (0:ℝ) U)

theorem previous_maximum {q L te H U:ℝ} {n N:ℕ} {hq:1<q} {h:Pair q L N hq} {B:BootstrapRegimeComparison.Constants}
    {Φ Ψ:Phases n} {G F:Graphs n} (p:Continuation B h n te H U Φ G Ψ F):
    EqOn (coordinateMaximum q L B.κ B.Λ (tags h) n Ψ F) (coordinateMaximum q L B.κ B.Λ (tags h) n Φ G) (Icc te H):=by
  intro t ht
  have hp (j:Fin (n+1)) (m:Fin 2):Ψ j m t=Φ j m t:=p.keepPhase j m (mem_Iic.mpr ht.2)
  simp only [coordinateMaximum,actualParameters,hp,p.keepGraph t ht]

theorem eventually_right {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) {q:ℝ} (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (hC:C.positive) (hB:B.admissible) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hw:B.κ=κ) (hl:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ)
    (hgCap:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ} {r:Reference},
    Regime C B r h H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H → H<1 → 0≤te →
    ∀(Φ:Phases n)(G:Graphs n),PhaseData h n Φ H → (∀t∈Icc te H,GraphData B h n G t) →
      ∃U∈Ioc H (1:ℝ),∃(Ψ:Phases n)(F:Graphs n),Continuation B h n te H U Φ G Ψ F:=by
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have v:K.valid κ:=BootstrapCommonGraphs.valid hκ hκmax
  have hs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hC.2.2.2.2.2.2.2.1.le
  have τpos:=v.2.2.2.2.2.2.2.2.1
  have hJ:=v.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapGraphGeometryExtension.eventually_right hκ hκmax h3 hC hcs hu hδ ha hk,
    BootstrapCoarserClock.eventually_short h3 C B hs τpos,BootstrapCoarserGraphIdentification.eventually_cap h3 hJ]
    with L original short cap
  intro N n hq h H te r hg hc hEnd hte Φ G old oldG
  have hH:=hg.2.2.choose_spec.2.1.1
  obtain ⟨V,hV,physical⟩:=original hg hc hEnd
  obtain ⟨P,hP,Ψ,hΨ,keep,pc⟩:=BootstrapContinuedParameters.on_right hg hu hδ hEnd hc Φ old
  have lower (j:Fin n):H/tau q L j<K.τStar:=short hg ⟨hH.1,le_rfl⟩ hc j j.isLt H ⟨hH.1,le_rfl⟩
  have ages:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,∀j:Fin n,t/tau q L j<K.τStar:=
    eventually_all.mpr fun j=>(continuous_id.div_const (tau q L j)).continuousWithinAt.eventually_lt
      continuousWithinAt_const (lower j)
  obtain ⟨A,hA,age⟩:=right_interval hH.1 hEnd ages
  let U:=min V (min A P)
  have huV:U≤V:=min_le_left ..
  have huA:U≤A:=(min_le_right V (min A P)).trans (min_le_left ..)
  have huP:U≤P:=(min_le_right V (min A P)).trans (min_le_right ..)
  have huH:H<U:=lt_min hV.1 (lt_min hA.1 hP.1)
  have hu1:=huV.trans hV.2
  have IU:Icc (0:ℝ) U⊆Icc 0 P:=Icc_subset_Icc le_rfl huP
  have clock (j:Fin n):U/tau q L j≤K.τStar:=(age U ⟨huH.le,huA⟩ j).le
  have clk (t:ℝ) (ht:t≤U) (j:Fin n):t/tau q L j≤K.τStar:=
    ((div_le_div_iff_of_pos_right (tau_pos q L j)).mpr ht).trans (clock j)
  obtain ⟨F,hF⟩:=physical U ⟨huH,huV⟩
  have hpc (j:Fin (n+1)) (m:Fin 2):=(pc j m).mono IU
  refine ⟨U,⟨huH,hu1⟩,Ψ,F,⟨fun j m=>⟨(hΨ j m).1.mono IU,(hΨ j m).2.1,fun t ht=>(hΨ j m).2.2 t (IU ht)⟩,
    keep,hpc,?_,?_,?_⟩⟩
  · intro t ht j i m
    obtain ⟨rep,summable,bound⟩:=BootstrapCoarserGraphIdentification.profile h3 hF ht (ht.2.trans hu1) j (cap j) (clk t ht.2 j) i m
    have hcg:K.Cg≤2*B.Cg:=by linarith only [hgCap,hB.2.2.2.2.1]
    simp only [hw,hl]
    exact ⟨rep,summable,bound.trans (mul_le_mul_of_nonneg_right hcg (sq_nonneg _))⟩
  · intro t ht j i m
    have htu:=ht.2.trans huH.le
    exact BootstrapCoarserGraphIdentification.identify h3 hF ⟨hte.trans ht.1,htu⟩ (htu.trans hu1) hw
      (oldG t ht) j (cap j) (clk t htu j) i m
  · rw [hw,hl]
    exact BootstrapContinuousMaterialMaximum.on_history h h3 hu1 hF clock hpc

end EulerLean.Patch.BootstrapRetainedGraphExtension
