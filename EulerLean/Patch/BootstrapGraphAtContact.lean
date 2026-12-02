import EulerLean.Patch.BootstrapGraphGeometryExtension
import EulerLean.Patch.BootstrapSectionRestriction

/-! A single original-disk analytic history at a possible supremum of
regimes. Earlier regimes may have different witnesses. Continuity of the
physical centers transfers a uniform positive gap at the contact time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGraphAtContact
open Set Filter Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapRegimeGeometry
open BootstrapRegimeComparison BootstrapSectionTimes Definition41 BootstrapGraphClearance BootstrapCoarserGraphHistory
open BootstrapStageNeighborhood BootstrapSectionRestriction
open private geometry near from EulerLean.Patch.BootstrapGraphGeometryExtension
open scoped Topology

/-- The raw material theorem accepts just the uniform original physical
clearances, all the way through the current closed horizon. -/
theorem eventually_from_clearance {κ q δ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q) (hδ:0<δ) (hδmax:δ≤1/64):
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ}{hq:1<q}{h:Pair q L N hq}{H:ℝ},
    n≤N → H∈Icc (0:ℝ) 1 → (∀t∈Icc (0:ℝ) H,Strict h δ n t) →
    (0<H → ∃F:Graphs n,Data h hκ K n H F) ∧
    (H<1 → ∃U∈Ioc H (1:ℝ),∀T∈Ioc H U,∃F:Graphs n,Data h hκ K n T F):=by
  dsimp only
  let v:=BootstrapCommonGraphs.valid hκ hκmax
  filter_upwards [BootstrapOriginalGraphProducer.eventually_from_geometry hκ v.2.2.2.2.2.2.2.1.1 h3 hδ hδmax
    (BootstrapCommonGraphs.producer hκ hκmax)] with L raw
  intro N n hq h H hn hH full
  have atT (T:ℝ) (hp:0<T) (hT:T≤1) (strict:∀t∈Icc (0:ℝ) T,Strict h δ n t):
      ∃G:Graphs n,Data h hκ (BootstrapCommonGraphs.selected hκ hκmax) n T G:=
    raw (fun _ _=>allowance n) hp hT hn (fun _ _ _ j=>if_pos j.isLt)
      (fun m t ht=>geometry h3 ⟨ht.1,ht.2.trans hT⟩ (strict t ht) m)
  refine ⟨fun hp=>atT H hp hH.2 full,?_⟩
  intro hEnd
  obtain ⟨U,hU,post⟩:=right_interval hH.1 hEnd (near h3 hH (full H ⟨hH.1,le_rfl⟩))
  refine ⟨U,hU,?_⟩
  intro T ht
  apply atT T (hH.1.trans_lt ht.1) (ht.2.trans hU.2)
  intro s hs
  rcases le_or_gt s H with hle|hp
  · exact full s ⟨hs.1,hle⟩
  · exact post s ⟨hp.le,hs.2.trans ht.2⟩

/-- The two exact essential supports at a first contact. The fixed small
physical core is at the full original age. -/
def Carriers {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (δ H:ℝ):Prop:=
  ∀m k (_:k≤N) i,SourceEssentialSupport.essentialSupport (tags h m k i H)⊆
    Metric.ball (reference h m H+(R L k:Plane)) (δ*R L k) ∧
    SourceEssentialSupport.essentialSupport (tags h m k i H)⊆Metric.ball (centers h m k H i) (d q L k/256)

theorem eventually_from_prefixes {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} (hC:C.positive)
    (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ} {B:BootstrapRegimeComparison.Constants} {r:Reference},
    H∈Ioc (0:ℝ) 1 → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H →
    (∀t∈Ico (0:ℝ) H,Regime C B r h t) → Carriers h C.δloc H → ∀t∈Icc (0:ℝ) H,Strict h C.δloc n t:=by
  filter_upwards [BootstrapGraphClearance.eventually_all h3 hC hcs hu hδ ha hk] with L all
  intro N n hq h H B r hH hc old disks
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have ch (t:ℝ) (ht:t∈Ico (0:ℝ) H):inStage q L N n t C.hStar C.Rout (tags h) 1 .chart t:=
    (inStage_prefix h h3 ht.1 unit ht.2.le 1 .chart le_rfl).mpr
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le 1)
  intro t ht
  rcases ht.2.eq_or_lt with eq|lt
  · subst t
    refine ⟨fun m k hkN i=>(disks m k hkN i).1,?_,?_⟩
    · intro m k hkN i
      have hs:(1/8:ℝ)≤allowance n k:=by unfold allowance;split <;> norm_num
      exact (disks m k hkN i).2.trans (Metric.ball_subset_ball (by nlinarith only [mul_le_mul_of_nonneg_right hs (d_pos q L k).le]))
    · intro m k hkN i j ne
      have atLimit:H∈closure (Ico (0:ℝ) H):=by rw [closure_Ico hH.1.ne];exact ⟨hH.1.le,le_rfl⟩
      have cont:=(((center_continuous h h3 m k i).sub (center_continuous h h3 m k j)).norm H unit).mono
        (show Ico (0:ℝ) H⊆Icc 0 1 from fun t ht=>⟨ht.1,ht.2.le.trans hH.2⟩)
      have lower: (allowance n k+1/32)*d q L k≤‖centers h m k H i-centers h m k H j‖:=
        ContinuousWithinAt.closure_le atLimit continuousWithinAt_const cont fun t ht=>
          (separation_margin (old t ht) hcs hu hδ ha hk (ch t ht) ⟨ht.1,le_rfl⟩ m k hkN i j ne).le
      exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by norm_num:(0:ℝ)<1/32)) (d_pos q L k)).trans_le lower
  · exact all (old t ⟨ht.1,lt⟩) (ch t ⟨ht.1,lt⟩) t ⟨ht.1,le_rfl⟩

end EulerLean.Patch.BootstrapGraphAtContact
