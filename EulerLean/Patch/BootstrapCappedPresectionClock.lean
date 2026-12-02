import EulerLean.Patch.BootstrapPresectionClock

/-! The adjacent donor stays in its compact stages until its first outgoing
section or the end of the tested physical prefix, whichever occurs first. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCappedPresectionClock
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapChartClock
variable {q L H t:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

def Before (C:BootstrapRegimeGeometry.Constants) (h:Pair q L N hq) (j:ℕ) (H t:ℝ):Prop:=
  t∈Icc (0:ℝ) H ∧ ∀u:ℝ,outgoing q L N j H C.hStar C.Rout (tags h)=some u → t≤u

theorem before_of_hit (hg:Regime C B r h H) (hn:n≤N) (hit:outgoing q L N n H C.hStar C.Rout (tags h)=some t):Before C h n H t:=
  ⟨BootstrapOutgoingPairGeometry.entry_mem hg hn hit,fun _ hu=>(Option.some.inj (hit.symm.trans hu)).le⟩

theorem schedule (hg:Regime C B r h H) (hL:Real.log 8≤L) (hn:n<N) (hd:Before C h (n+1) H t):
    t∈Icc (0:ℝ) H ∧ inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t ∧
    t≤(B.Csched+C.Tplus)*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j)):=by
  have hCs:=add_nonneg hg.2.2.choose_spec.2.2.1.2.2.2.2.2.2.2.2.2.1.le hg.2.1.1.2.2.2.2.2.2.2.1.le
  have cap:t≤cappedOutgoing C h H (n+1):=by
    cases he:outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
    | none=>simpa [cappedOutgoing,he] using hd.1.2
    | some te=>simpa [cappedOutgoing,he] using hd.2 te he
  refine ⟨hd.1,Or.inr ⟨hn,?_⟩,(cap.trans (capped_outgoing_le hg hL hn)).trans
    (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hg.1 hL (n+1) N) hCs)⟩
  intro ts hit
  rw [(ordinary_sections hn (tags h)).1] at hit
  cases he:outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
  | none=>simp [he] at hit
  | some te=>
    rw [he,Option.bind_some] at hit
    exact (hd.2 te he).trans (first_mem hit).1

open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory SourceNormalizationJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapChartClock BootstrapReceiverEquation
open scoped ENNReal Topology

variable {te κ:ℝ}

theorem tracks (hg:Regime C B r h H) (hl:Real.log 8≤L) (hscale:Real.log 2≤3*alpha q*L)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hn:n<N)
    (hd:Before C h (n+1) H te)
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

end EulerLean.Patch.BootstrapCappedPresectionClock
