import EulerLean.Patch.BootstrapStrictChartGap
import EulerLean.Patch.BootstrapStageNeighborhood
import EulerLean.Patch.BootstrapArcMaterialScaling
import EulerLean.Patch.BootstrapCoarserGraphGeometry

/-! Common original Euler carriers and genuine interior separation for the
analytic observer, at every time up through the old endpoint. Coarser
charts have strictly more than half a unit of clearance. All stages use
the small full-age support supplied by the original patch quantity. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGraphClearance
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry BootstrapSectionTimes Definition41 SourceEssentialSupport
open BootstrapMaterialRadius BootstrapStageNeighborhood
open private scaled_gap from EulerLean.Patch.Lemma42StageGeometry
open scoped ENNReal Topology

def allowance (n k:ℕ):ℝ:=if k<n then 1/2 else 1/8

structure Strict {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (δ:ℝ) (n:ℕ) (t:ℝ):Prop where
  macroSupport : ∀m k (_:k≤N) i,essentialSupport (tags h m k i t)⊆Metric.ball (reference h m t+(R L k:Plane)) (δ*R L k)
  coreSupport : ∀m k (_:k≤N) i,essentialSupport (tags h m k i t)⊆Metric.ball (centers h m k t i) (allowance n k*d q L k/32)
  separation : ∀m k (_:k≤N) (i j:Fin 4),i≠j → allowance n k*d q L k<‖centers h m k t i-centers h m k t j‖

variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference}

theorem separation_margin (hg:Regime C B r h H) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16)
    (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H) {t:ℝ} (ht:t∈Icc (0:ℝ) H)
    (m:Fin 2) (k:ℕ) (hkN:k≤N) (i j:Fin 4) (ne:i≠j):
    (allowance n k+1/32)*d q L k<‖centers h m k t i-centers h m k t j‖:=by
  have geo:=hg.2.2.choose_spec.2.1
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans geo.1.2⟩
  have rows:=geo.2.2 m k hkN t ht
  have hd:=d_pos q L k
  have chart (hs:inStage q L N k H C.hStar C.Rout (tags h) m .chart t):=
    BootstrapStrictChartGap.physical_margin h hg.1 m ht1 hu hδ (rows.2.2.2.2.1 hs).1 i j ne
  by_cases low:k<n
  · rw [allowance,if_pos low]
    exact (mul_lt_mul_of_pos_right (by norm_num:(1/2:ℝ)+1/32<9/16) hd).trans
      (chart (BootstrapCoarserCharts.charts_on_prefix hc low.le ht.2 m))
  rw [allowance,if_neg low]
  obtain ⟨st,hs⟩:=covers (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hkN (tags h) m ht.1
  cases st with
  | chart => exact (mul_lt_mul_of_pos_right (by norm_num:(1/8:ℝ)+1/32<9/16) hd).trans (chart hs)
  | pair =>
    have gap:=((BootstrapStageMaterial.geometry hg ha hk m ht).1).separation k hkN i j (Finset.mem_erase_of_ne_of_mem ne.symm (Finset.mem_univ j))
    rw [Lemma42StageGeometry.allowance,if_pos hs] at gap
    exact (mul_lt_mul_of_pos_right (by norm_num:(1/8:ℝ)+1/32<3/4) hd).trans_le gap
  | arc =>
    obtain ⟨rfl,hkn,⟨ts,hts,hit⟩,prior⟩:=hs
    have harc:=(rows.2.2.2.2.2.1 ⟨rfl,hkn,⟨ts,hts,hit⟩,prior⟩ ts hit).1
    let b:=centers h 1 k t
    let z:=Vortex.centroid (b 0) (b 1) (b 2) (b 3)
    have pos (l:Fin 4):b l=z+d q L k • centered h 1 k t l:=by
      change b l=z+d q L k • ((d q L k)⁻¹ • (b l-z))
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,add_sub_cancel]
    have gap:=scaled_gap hd pos ((BootstrapStageMaterial.static hg.2.1 hk).arc _ harc) i j ne
    rw [hcs] at gap
    exact (mul_lt_mul_of_pos_right (by norm_num:(1/8:ℝ)+1/32<2*(1/8)) hd).trans_le gap

theorem eventually_all {q:ℝ} (h3:3≤q) {C:Constants} (hC:C.positive) (hcs:C.cstar=1/8)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ} {B:BootstrapRegimeComparison.Constants} {r:Reference},
      Regime C B r h H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H →
      ∀t∈Icc (0:ℝ) H,Strict h C.δloc n t:=by
  let M:=2*max C.Crot (max C.Carc C.Cpair)
  have hM:0≤M:=mul_nonneg (by norm_num) (hC.2.2.2.2.2.2.2.2.1.le.trans (le_max_left _ _))
  have cap (st:Stage):2*C.patchAllowance st≤M:=by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    cases st with
    | chart => exact le_max_left _ _
    | arc => exact (le_max_left _ _).trans (le_max_right _ _)
    | pair => exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨η₀,hη,_,small⟩:=SupportScale.exists_threshold hM (by norm_num:(0:ℝ)<1/256)
  filter_upwards [SourceEtaSmall.eventually_all_small h3 hη] with L hsmall
  intro N n hq h H B r hg hc t ht
  have geo:=hg.2.2.choose_spec.2.1
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans geo.1.2⟩
  refine ⟨fun m k hkN i=>(geo.2.2 m k hkN t ht).2.1 i,?_,fun m k hkN i j ne=>
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by norm_num:(0:ℝ)<1/32)) (d_pos q L k)).trans
      (separation_margin hg hcs hu hδ ha hk hc ht m k hkN i j ne)⟩
  intro m k hkN i
  have hd:=d_pos q L k
  have age:0≤t/tau q L k:=div_nonneg ht.1 (tau_pos q L k).le
  have hz:=small (eta q L k) (eta_pos q L k) (hsmall.2 k).2.1 _ age (geo.2.2 m k hkN t ht).1
  obtain ⟨st,_,hp⟩:=all_stage_quantity geo m hkN ht i
  have hcomp:IsCompact (essentialSupport (tags h m k i t)):=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_essentialSupport _)
      ((geo.2.2 m k hkN t ht).2.1 i |>.trans Metric.ball_subset_closedBall)
  have nonempty:(essentialSupport (tags h m k i t)).Nonempty:=by
    rw [disk_image h h3 m k i ht1]
    exact (Metric.nonempty_closedBall.mpr (a_pos q L k).le).image _
  have bound:=((BootstrapPatchQuantity.le_iff hd (eta_pos q L k) age hcomp nonempty).mp (hp.trans (cap st))).2.2.2
  have hσ:(1/8:ℝ)≤allowance n k:=by unfold allowance;split <;> norm_num
  refine bound.trans (Metric.closedBall_subset_ball ?_)
  calc
    M*(d q L k*_) = d q L k*(M*_) := by ring
    _ < d q L k*(1/256:ℝ) := mul_lt_mul_of_pos_left hz hd
    _ ≤ allowance n k*d q L k/32 :=by nlinarith only [mul_le_mul_of_nonneg_right hσ hd.le]

end EulerLean.Patch.BootstrapGraphClearance
