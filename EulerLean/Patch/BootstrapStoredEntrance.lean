import EulerLean.Patch.BootstrapPresectionMaximum
import EulerLean.Patch.BootstrapCommonGraphs
import EulerLean.Patch.BootstrapInitialComparison

/-! The full initial value in (5.24) for the actual retained paths. At a
finest donor hit the graphs represent the original disks. At a later
hit, uniqueness of the radial profile identifies the evolved graphs
with those integrated from physical time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStoredEntrance
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open CircularMultiplier WeightedWienerSpace SourceNormalizationJetsC1
open scoped Topology

theorem zero {q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {Φ:Phases n} {G:Graphs n}
    {B:BootstrapRegimeComparison.Constants} (h3:3≤q) (hm:BootstrapOriginalLowerData.Matching h n)
    (hB:B.admissible) (hΦ:PhaseData h n Φ 0) (hG:GraphData B h n G 0) :
    PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G 0=0 := by
  have hp (j:Fin (n+1)):actualParameters q L (tags h 1) j (Φ j 1) 0=
      actualParameters q L (tags h 0) j (Φ j 0) 0:=by
    have he:=BootstrapOriginalLowerData.axes_eq h3 hm (Nat.le_of_lt_succ j.isLt)
    have hθ:Φ j 1 0=Φ j 0 0:=by rw [(hΦ j 1).2.1,(hΦ j 0).2.1,he]
    let F:=fun (z:FullChartSmooth.AxesOffset) (θ:ℝ)=>
      ((Intrinsic.A z.1.1 z.1.2,ActualSaddle.U z.1.1 z.1.2,ActualSaddle.V z.1.1 z.1.2),(θ,z.2))
    exact congrArg₂ F he hθ
  let b:=fun m j i=>center (tags h m j i 0)
  have hcent (j:ℕ) (hj:j≤n):b 1 j=b 0 j:=by
    change centers h 1 j 0=centers h 0 j 0
    rw [BootstrapInitialSections.centers_zero,BootstrapInitialSections.centers_zero,hm j hj]
  have hcc (j:Fin n):HierarchyAlignedPositions.alignedCenterDifference L b n j=0:=by
    simp [HierarchyAlignedPositions.alignedCenterDifference,HierarchyAlignedPositions.centerDifference,
      HierarchyAlignedPositions.center,hcent j j.isLt.le,hcent n le_rfl]
  have hG0:=BootstrapInitialComparison.graph_data hB h n
  have hg (j:Fin n) (i:Fin 4) (m:Fin 2):G j i m 0=0:=by
    have hrep:coefficients (weight (B.κ/4) 1) (G j i m 0)=coefficients (weight (B.κ/4) 1) 0:=by
      simpa only [zero_div] using (graph_coefficients hG j i m).symm.trans (graph_coefficients hG0 j i m)
    exact WeightedWienerAlgebra.coefficients_injective (weight_pos (B.κ/4) 1) hrep
  have hc:coordinateMaximum q L B.κ B.Λ (tags h) n Φ G 0=0:=by
    have hpar (j:Fin n):actualParameters q L (tags h 1) j (Φ j.castSucc 1) 0=
        actualParameters q L (tags h 0) j (Φ j.castSucc 0) 0:=hp j.castSucc
    simp only [coordinateMaximum,show (fun m j i=>center (tags h m j i 0))=b from rfl,hcc,
      hpar,zero_div,mul_zero,sub_zero,hg,sub_self,norm_zero,Real.toNNReal_zero,coefficients,
      wienerNorm,lp.coeFn_zero,Pi.zero_apply,mul_zero,tsum_zero,←bot_eq_zero,Finset.sup_bot,max_self]
    rfl
  have hf:actualParameters q L (tags h 1) n (Φ (Fin.last n) 1) 0=
      actualParameters q L (tags h 0) n (Φ (Fin.last n) 0) 0:=hp (Fin.last n)
  simp only [PresectionEntryDiscrepancy.size,hf,sub_self,smul_zero,norm_zero,hc,add_zero]

theorem eventually_small {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n →
      n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      PhaseData h n Φ te → GraphData B h n G te →
      PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G te≤tol*epsilon q L n := by
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have hK:=BootstrapCommonGraphs.valid hκ hκmax
  dsimp only
  intro q h3 C r hr hu hδ ha hk B hB hcs hκeq hΛ tol htol
  obtain ⟨D,hD,hrow⟩:=BootstrapPresectionMaximum.eventually_slope h3 hr hu hδ ha hk B hB hκ K hK
  obtain ⟨_,_,hist⟩:=BootstrapPresectionIntegral.eventually_on_tracks h3 hr (hcs.le.trans (by norm_num))
    hu hδ ha hk B hB hκ K hK hD
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  have hτStar:=hK.2.2.2.2.2.2.2.2.1
  filter_upwards [hist tol htol,hrow,BootstrapCommonGraphs.histories hκ hκmax h3 C hr.1 hcs hu hδ ha hk,
    BootstrapCoarserClock.eventually_short h3 C B hCs hτStar,
    BootstrapCoarserGraphIdentification.eventually_cap h3 hK.2.2.2.2.2.2.2.2.2.2.2.1,
    eventually_scale_admissible h3] with L hhist hslope graphs clock cap hl
  intro H te N n hq h Φ G hg hz hm hn hd hΦ hG
  obtain ⟨hte,hc,_⟩:=BootstrapPresectionClock.schedule hg hl.1 hn hd
  rcases eq_or_lt_of_le hte.1 with he|hpos
  · subst te
    rw [zero h3 hm hB hΦ hG]
    exact mul_nonneg htol.le (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
  obtain ⟨G₀,hG₀⟩:=graphs hg hpos hte.2 hc
  have hte1:te≤1:=hte.2.trans hg.2.2.choose_spec.2.1.1.2
  have hshort (j:Fin n):te/tau q L j≤K.τStar:=(clock hg hte hc j j.isLt te ⟨hte.1,le_rfl⟩).le
  have hE:=BootstrapCoarserGraphIdentification.maximum_eq h3 hG₀ ⟨hte.1,le_rfl⟩ hte1 hκeq hG (fun j=>cap j) hshort Φ K.Λ
  have hW:=(hhist hg hz hm hn hd hΦ hG₀ (hslope hg hz hn hd hΦ hG₀)).2.2.2.2.1
  unfold PresectionEntryDiscrepancy.size at hW ⊢
  rw [hΛ]
  simpa only [BootstrapCoarserParameterFlow.parameters_eq h h3 ⟨hte.1,hte1⟩,hE] using hW

end EulerLean.Patch.BootstrapStoredEntrance
