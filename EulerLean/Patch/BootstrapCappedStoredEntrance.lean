import EulerLean.Patch.BootstrapCappedPresectionMaximum
import EulerLean.Patch.BootstrapStoredEntrance

/-! The full inherited physical discrepancy is small at every preliminary
endpoint, including a prefix where its adjacent donor has yet to exit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCappedStoredEntrance
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open CircularMultiplier WeightedWienerSpace SourceNormalizationJetsC1
open BootstrapCappedPresectionClock
open scoped Topology

theorem eventually_small {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n →
      n<N → Before C h (n+1) H te →
      PhaseData h n Φ te → GraphData B h n G te →
      PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G te≤tol*epsilon q L n := by
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have hK:=BootstrapCommonGraphs.valid hκ hκmax
  dsimp only
  intro q h3 C r hr hu hδ ha hk B hB hcs hκeq hΛ tol htol
  obtain ⟨D,hD,hrow⟩:=BootstrapCappedPresectionMaximum.eventually_slope h3 hr hu hδ ha hk B hB hκ K hK
  obtain ⟨_,_,hist⟩:=BootstrapCappedPresectionIntegral.eventually_on_tracks h3 hr (hcs.le.trans (by norm_num))
    hu hδ ha hk B hB hκ K hK hD
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  have hτStar:=hK.2.2.2.2.2.2.2.2.1
  filter_upwards [hist tol htol,hrow,BootstrapCommonGraphs.histories hκ hκmax h3 C hr.1 hcs hu hδ ha hk,
    BootstrapCoarserClock.eventually_short h3 C B hCs hτStar,
    BootstrapCoarserGraphIdentification.eventually_cap h3 hK.2.2.2.2.2.2.2.2.2.2.2.1,
    eventually_scale_admissible h3] with L hhist hslope graphs clock cap hl
  intro H te N n hq h Φ G hg hz hm hn hd hΦ hG
  obtain ⟨hte,hc,_⟩:=BootstrapCappedPresectionClock.schedule hg hl.1 hn hd
  rcases eq_or_lt_of_le hte.1 with he|hpos
  · subst te
    rw [BootstrapStoredEntrance.zero h3 hm hB hΦ hG]
    exact mul_nonneg htol.le (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
  obtain ⟨G₀,hG₀⟩:=graphs hg hpos hte.2 hc
  have hte1:te≤1:=hte.2.trans hg.2.2.choose_spec.2.1.1.2
  have hshort (j:Fin n):te/tau q L j≤K.τStar:=(clock hg hte hc j j.isLt te ⟨hte.1,le_rfl⟩).le
  have hE:=BootstrapCoarserGraphIdentification.maximum_eq h3 hG₀ ⟨hte.1,le_rfl⟩ hte1 hκeq hG (fun j=>cap j) hshort Φ K.Λ
  have hW:=(hhist hg hz hm hn hd hΦ hG₀ (hslope hg hz hn hd hΦ hG₀)).2.2.2.2.1
  unfold PresectionEntryDiscrepancy.size at hW ⊢
  rw [hΛ]
  simpa only [BootstrapCoarserParameterFlow.parameters_eq h h3 ⟨hte.1,hte1⟩,hE] using hW

end EulerLean.Patch.BootstrapCappedStoredEntrance
