import EulerLean.Patch.BootstrapGraphAtContact
import EulerLean.Patch.BootstrapAccidentalPatchBoundary
import EulerLean.Patch.BootstrapCoarserGraphIdentification

/-! The original analytic graph at a positive supremum, obtained using
only every strictly earlier regime and its proved half-macro confinement.
It agrees with every stored graph wherever that graph represents the
same original Euler disk, even for varying earlier witnesses. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalGraphAtSupremum
open Set Filter Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapRegimeGeometry
open BootstrapRegimeComparison BootstrapSectionTimes Definition41 BootstrapCoarserGraphHistory BootstrapGraphAtContact
open BootstrapSectionRestriction
open scoped Topology

theorem eventually_carriers {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} (hC:C.positive):
    ∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ} {B:BootstrapRegimeComparison.Constants} {r:Reference},
      H∈Ioc (0:ℝ) 1 →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Proposition45Parameters.conclusion (H:=t) C h) → Carriers h C.δloc H:=by
  let M:=2*max C.Crot (max C.Carc C.Cpair)
  have hM:0≤M:=mul_nonneg (by norm_num) (hC.2.2.2.2.2.2.2.2.1.le.trans (le_max_left _ _))
  have cap (st:Stage):2*C.patchAllowance st≤M:=by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    cases st with
    | chart =>exact le_max_left _ _
    | arc =>exact (le_max_left _ _).trans (le_max_right _ _)
    | pair =>exact (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [BootstrapPhysicalCoreMargin.eventually_all h3 hM (by norm_num:(0:ℝ)<1/256)] with L support
  intro N hq h H B r hH before mode k hk i
  refine ⟨BootstrapAccidentalPatchBoundary.macro_at_boundary h3 hC hH (fun t ht=>(before t ht).2) mode hk i,?_⟩
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have contact:H∈closure (Ico (0:ℝ) H):=by rw [closure_Ico hH.1.ne];exact ⟨hH.1.le,le_rfl⟩
  have sub:Ico (0:ℝ) H⊆Icc 0 1:=fun t ht=>⟨ht.1,ht.2.le.trans hH.2⟩
  have cont:=((BootstrapNativePatchContinuity.quantity_continuous h h3 mode k i) H unit).mono sub
  have bound:BootstrapPatchQuantity.quantity (d q L k) (eta q L k) (H/tau q L k) (tags h mode k i H)≤M:=
    ContinuousWithinAt.closure_le contact cont continuousWithinAt_const fun t ht=>by
      have geo:=(before t ht).1.2.2.choose_spec.2.1
      obtain ⟨st,_,hp⟩:=all_stage_quantity geo mode hk ⟨ht.1,le_rfl⟩ i
      exact hp.trans (cap st)
  have hr:((1/256):ℝ)*d q L k=d q L k/256:=by ring
  simpa only [hr,BootstrapFinitePair.centers] using support h mode k i H unit bound

structure Physical {q L H κ:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq) (hκ:0<κ) (K:Parameters)
    (B:BootstrapRegimeComparison.Constants) (F:Graphs n):Prop where
  history : Data h hκ K n H F
  clocks : ∀j:Fin n,H/tau q L j≤K.τStar/2
  graphs : ∀t∈Icc (0:ℝ) H,GraphData B h n F t
  unique : ∀t∈Icc (0:ℝ) H,∀G:Graphs n,GraphData B h n G t → ∀(j:Fin n)(i:Fin 4)(m:Fin 2),
    let v:=(t/tau q L j)/(eta q L j)^2
    F j i m v=G j i m v

theorem eventually_physical {κ q:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (hC:C.positive) (hB:B.admissible) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hw:B.κ=κ) (hl:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ)
    (hgCap:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg):
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ} {r:Reference},
    H∈Ioc (0:ℝ) 1 → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H →
    (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Proposition45Parameters.conclusion (H:=t) C h) →
    (∃F:Graphs n,Physical (H:=H) h hκ K B F) ∧
    (H<1 → ∃U∈Ioc H (1:ℝ),∀T∈Ioc H U,∃G:Graphs n,Data h hκ K n T G):=by
  dsimp only
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have v:=BootstrapCommonGraphs.valid hκ hκmax
  have hs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hC.2.2.2.2.2.2.2.1.le
  have hpτ:0<K.τStar:=v.2.2.2.2.2.2.2.2.1
  have hJ:=v.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [eventually_from_clearance hκ hκmax h3 hC.1 hC.2.1.le,
    eventually_from_prefixes h3 hC hcs hu hδ ha hk,eventually_carriers h3 hC,
    BootstrapCoarserClock.eventually_short h3 C B hs (half_pos hpτ),BootstrapCoarserGraphIdentification.eventually_cap h3 hJ]
    with L raw clearance disks short cap
  intro N n hq h H r hH hc before
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have pair:=raw (hc.resolve_left (by decide)).1.le unit
    (clearance hH hc (fun t ht=>(before t ht).1) (disks hH before))
  obtain ⟨F,history⟩:=pair.1 hH.1
  have ch (t:ℝ) (ht:t∈Ico (0:ℝ) H):inStage q L N n t C.hStar C.Rout (tags h) 1 .chart t:=
    (inStage_prefix h h3 ht.1 unit ht.2.le 1 .chart le_rfl).mpr
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le 1)
  have clock (j:Fin n):H/tau q L j≤K.τStar/2:=by
    have contact:H∈closure (Ico (0:ℝ) H):=by rw [closure_Ico hH.1.ne];exact ⟨hH.1.le,le_rfl⟩
    exact ContinuousWithinAt.closure_le contact (continuous_id.div_const (tau q L j)).continuousWithinAt
      continuousWithinAt_const fun t ht=>(short (before t ht).1 ⟨ht.1,le_rfl⟩ (ch t ht) j j.isLt t ⟨ht.1,le_rfl⟩).le
  have small (t:ℝ) (ht:t≤H) (j:Fin n):t/tau q L j≤K.τStar:=
    ((div_le_div_iff_of_pos_right (tau_pos q L j)).mpr ht).trans ((clock j).trans (half_le_self hpτ.le))
  refine ⟨⟨F,history,clock,?_,?_⟩,pair.2⟩
  · intro t ht j i m
    obtain ⟨rep,summable,bound⟩:=BootstrapCoarserGraphIdentification.profile h3 history ht (ht.2.trans hH.2) j (cap j) (small t ht.2 j) i m
    have hcg:K.Cg≤2*B.Cg:=by linarith only [hgCap,hB.2.2.2.2.1]
    simp only [hw,hl]
    exact ⟨rep,summable,bound.trans (mul_le_mul_of_nonneg_right hcg (sq_nonneg _))⟩
  · intro t ht G hG j i m
    exact BootstrapCoarserGraphIdentification.identify h3 history ht (ht.2.trans hH.2) hw hG j (cap j) (small t ht.2 j) i m

end EulerLean.Patch.BootstrapOriginalGraphAtSupremum
