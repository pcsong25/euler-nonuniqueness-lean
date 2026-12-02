import EulerLean.Patch.BootstrapReceiverEquation
import EulerLean.Patch.BootstrapOutgoingPairGeometry

/-! The provisional closed-time supremum controls the absolute physical
expanding difference from entrance onward, including every early time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapWeightedChartDifference
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open BootstrapChartMaterial BootstrapReceiverEquation CurrentWeightedDifferenceIntegral

theorem upper {q L H te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) (hL:0<L) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hn:n<N) (hd:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (hS:0≤S) (hEnd:time te (tau q L n) S≤H)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S)) :
    ∀s∈Icc (0:ℝ) S,weight (nativeRate h n te) s*|physical h n te s|≤2*B.Cw*epsilon q L n := by
  obtain ⟨Φ,G,hall⟩:=current_weighted_guards hg hL hn
  obtain ⟨hAt,hRate,_⟩:=hall hd hS hEnd hc
  let a:=BootstrapRegimeComparison.rate h te n Φ
  let D:=ReceiverFineWeightedIntegral.actualDifference q L te n (tags h) Φ
  have he:(te+tau q L n*S-te)/tau q L n=S:=by field_simp [(tau_pos q L n).ne'];ring
  have ha:IntegrableOn a (Icc (0:ℝ) S):=by simpa only [he] using hAt.2.2.1
  have hCont:ContinuousOn (fun s=>(D s).1.2.1) (Icc (0:ℝ) S):=by simpa only [he] using hAt.2.2.2.1.fst.snd.fst
  have hu:=hAt.2.2.2.2.2.2.1
  simp only [he,ReceiverMaterialSupremum.errors,ReceiverMaterialSupremum.components] at hu
  have hnorm:ReceiverMaterialSupremum.weightedNorm a S (fun s=>(D s).1.2.1)≤2*B.Cw*epsilon q L n:=
    ((inv_mul_le_iff₀ (epsilon_pos hL q n)).mp hu).trans_eq (mul_comm _ _)
  intro s hs
  have ht:time te (tau q L n) s≤time te (tau q L n) S:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)
  have htH:time te (tau q L n) s∈Icc (0:ℝ) H:=⟨add_nonneg (BootstrapOutgoingPairGeometry.entry_mem hg hn hd).1
    (mul_nonneg (tau_pos q L n).le hs.1),ht.trans hEnd⟩
  have hb (mode:Fin 2):axes q L n (tags h mode) (time te (tau q L n) s)∈SourceQuietChartClosure.sourceBox:=
    source_box_of_chart hU hδ ((hg.2.2.choose_spec.2.1.2.2 mode n hn.le _ htH).2.2.2.2.1
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht mode)).1
  have hWt:weight (nativeRate h n te) s=weight a s:=by
    unfold weight
    congr 2
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hs.1] at hv
    exact (hRate v ⟨hv.1,hv.2.trans hs.2⟩).symm
  rw [hWt,physical,MaterialCombinedGeometricStop.actualDifference_trace Φ hb]
  simpa only [Real.norm_eq_abs] using (ReceiverMaterialSupremum.norm_le_iff hS ha hCont).mp hnorm s hs

end EulerLean.Patch.BootstrapWeightedChartDifference
