import EulerLean.Patch.BootstrapCoarserInitialDiscrepancy
import EulerLean.Patch.BootstrapReceiverEquation
import EulerLean.Patch.PresectionEntryEstimate

/-! Preparatory physical clock for p. 55. The outgoing option supplies the
actual finite schedule, both canonical histories and all original graph/phase
differences are continuous on the closed earlier interval, and only the
expanding component of that same physical discrepancy enters the next clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionClock
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory SourceNormalizationJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapChartClock BootstrapReceiverEquation
open scoped ENNReal Topology
variable {q L H te κ : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
variable {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}

theorem schedule (hg:Regime C B r h H) (hl:Real.log 8≤L) (hn:n<N)
    (hd:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te) :
    te∈Icc (0:ℝ) H ∧ inStage q L N n H C.hStar C.Rout (tags h) 1 .chart te ∧
    te≤(B.Csched+C.Tplus)*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j)) := by
  have hCs:=add_nonneg hg.2.2.choose_spec.2.2.1.2.2.2.2.2.2.2.2.2.1.le hg.2.1.1.2.2.2.2.2.2.2.1.le
  have hbound:=capped_outgoing_le hg hl (show n+1≤N from hn)
  rw [cappedOutgoing,hd,Option.getD_some] at hbound
  exact ⟨BootstrapOutgoingPairGeometry.entry_mem hg hn hd,Or.inr ⟨hn,fun ts hit=>
    ((BootstrapFiniteSections.positive_iff h hg.1 hg.2.2.choose_spec.2.1.1 hn hd).mp hit).1.1⟩,
    hbound.trans (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hg.1 hl (n+1) N) hCs)⟩

theorem tracks (hg:Regime C B r h H) (hl:Real.log 8≤L) (hscale:Real.log 2≤3*alpha q*L)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hn:n<N)
    (hd:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (hm:BootstrapOriginalLowerData.Matching h n) {hκ:0<κ} {K:Parameters} (hK:K.valid κ)
    {Φ:Phases n} {G:Graphs n} (hΦ:PhaseData h n Φ te) (hG:Data h hκ K n te G)
    (hshort:∀j:Fin n,te/tau q L j≤K.τStar) :
    let μ:=canonicalTags h
    let W:=PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G
    W 0=0 ∧ ContinuousOn W (Icc (0:ℝ) te) ∧
    ContinuousOn (fun s=>W (tau q L n*s)) (Icc (0:ℝ) (te/tau q L n)) ∧
    physical h n te 0=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n)) 0 := by
  obtain ⟨ht,hchart,_⟩:=schedule hg hl hn hd
  have ht1:te∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have Hstar:=hK.2.2.2.2.2.2.2.2.1.le
  have hz:=(BootstrapCoarserInitialDiscrepancy.initial_of_matching hg.1 hm ht.1 Hstar hΦ hG).2.2
  have hClosed:=(BootstrapNativeParameterJets.on_chart hg hl hscale hU hδ ht hchart hΦ).2.1
  have flow (m:Fin 2):=on_unit h hg.1 m
  have hC:=PresectionEntryDiscrepancy.continuous zero_lt_one ht1.2 ht.1 hκ (fun m=>(flow m).1)
    (fun m=>(flow m).2.1) (fun m=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters m) 1)
    (fun m=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters m) ⊤)
    (fun _=>N) (canonicalTags h) (initial h) (fun m j _ i=>((flow m).2.2 j i).1)
    (fun m j _ i=>(disk_properties h m j i).1 1) (fun m j _ i=>(disk_properties h m j i).2.2.2)
    (fun m j _ i=>((flow m).2.2 j i).2.1) Φ G hClosed hG.1.1.1 hshort
  refine ⟨hz,hC.1,hC.2 _ (mul_div_cancel₀ te (tau_pos q L n).ne').le,?_⟩
  have hm' (m:Fin 2):HierarchySourceCurrentWeightedDefectC1.unstable q L n (tags h m) te=
      (actualParameters q L (canonicalTags h m) n (Φ (Fin.last n) m) te).1.2.1:=by
    rw [BootstrapCoarserParameterFlow.parameters_eq h hg.1 ht1]
    exact ((hg.2.2.choose_spec.2.1.2.2 m n hn.le te ht).2.2.2.2.1
      (BootstrapCoarserCharts.charts_on_prefix hchart le_rfl le_rfl m)).1.2.1
  simpa only [physical,MaterialCombinedGeometricStop.physicalDifference,MaterialReceiverExpandingEquation.difference,time,mul_zero,add_zero]
    using congrArg₂ (·-·) (hm' 1) (hm' 0)

end EulerLean.Patch.BootstrapPresectionClock
