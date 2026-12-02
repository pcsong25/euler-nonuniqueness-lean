import EulerLean.Patch.BootstrapSharpImpulsePatch
import EulerLean.Patch.BootstrapCoarserSourceWeights
import EulerLean.Patch.BootstrapQuadraticComparison
import EulerLean.Patch.BootstrapLowerGraphComparison
import EulerLean.Patch.ReceiverSharpImpulseUnitIntegral

/-! The fine impulse row of (5.10) on the original two Euler flows.
The coarse and fine coordinate columns carry the Hessian scale pₙ². -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSharpImpulseRow
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral
open SelectedFineUpperOffsetAffineHelper ActivatedLargerObserverTailBounds
open scoped ENNReal Topology
open private with_majorant from EulerLean.Patch.ReceiverSharpImpulseUnitIntegral

def Price {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (C:BootstrapRegimeGeometry.Constants)
    (r:Reference) (κ:ℝ) (K:Parameters) (Cc:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s:ℝ) : ℝ :=
  let μ:=canonicalTags h
  let t:=time te (tau q L n) s
  let age:=t/tau q L n
  let A:=tau q L n*Scales.h L^beta q
  let p:=positionRatio q L n
  let B:=BootstrapQuietOffsetGrowth.coefficient*p^2
  let Tail:=BootstrapCoarserSourceWeights.coefficient C r*epsilon q L n*(1+age)^2
  (32*A+Tail)*‖actualImpulse q L te n μ Φ s‖+
    (1044480+552960*K.Cy)*B*coordinateMaximum q L κ K.Λ μ n Φ G t+
    2048*Cc*B*‖actualDifference q L te n μ Φ s‖+Tail*(B*age+64)+2048*C.Crot*p^2*(eta q L n)^2

theorem eventually_on_prefix_of_zero :
    ∃Cc≥(1:ℝ),∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
        {K:Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      ∀te s:ℝ,let t:=time te (tau q L n) s
      t∈Ioo (0:ℝ) T → (∀j:Fin n,t/tau q L j≤K.τStar) →
      let X:=actualImpulse q L te n (canonicalTags h) Φ
      HasDerivAt X (deriv X s) s ∧ ‖deriv X s‖≤Price h C r κ K Cc n Φ G te s := by
  obtain ⟨Cc,hCc,hFine⟩:=HierarchyQuietSelectedCoarseSlopeC1.fine_configuration_of_charts
  obtain ⟨_,_,hLower⟩:=BootstrapLowerGraphComparison.projections
  refine ⟨Cc,hCc,?_⟩
  intro q h3 C hC
  obtain ⟨_,_,Cp,_,hScaled⟩:=BootstrapQuadraticComparison.eventually_all_of_zero h3
  filter_upwards [hScaled,BootstrapSharpImpulsePatch.eventually_on_chart h3 C hC,
    BootstrapChartMaterial.eventually_chart_margins (r:=1/2) h3 (le_rfl:(0:ℝ)≤0) hC.1 (by norm_num),
    SourceEtaSmall.eventually_all_small h3 zero_lt_one] with L hsc hsharp hl hη
  intro H T κ N n hq h hκ K B r Φ G hg hzero hK hu hδ ha hk hT hc hΦ hG te s t ht hclock
  let μ:=canonicalTags h
  let Ω:=fun mode=>(h.evolution mode).vorticity
  let Z:=fun mode=>reference h mode t
  have hn:=((hc.resolve_left (by decide)).1).le
  have hU (mode:Fin 2):=on_unit h h3 mode
  have hEnd:=hT.2.trans hg.2.2.choose_spec.2.1.1.2
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1.le,ht.2.le.trans hT.2⟩
  have htU:t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le.trans hEnd⟩
  obtain ⟨hrow,_,hJets⟩:=BootstrapNativeParameterJets.on_chart hg hl.1 hl.2.1 hu hδ hT hc hΦ
  have hPar (mode:Fin 2):=(hrow (Fin.last n) t (Ioo_subset_Icc_self ht) mode).2
  have hsize:2*d q L n≤C.δloc*R L n:=by linarith only [hl.2.2.2 n]
  have hUpper:=fine_upper_offset_from_original hl.1 hC.1.le hC.2.1.le n (fun _=>N) (fun _=>hn)
    (fun _=>1) Ω _ _ (fun mode=>(hU mode).1) μ (initial h) (fun mode j _ i=>((hU mode).2.2 j i).1)
    (fun mode j _ i=>(disk_properties h mode j i).1 1) (fun mode j _ i=>(disk_properties h mode j i).1 ⊤)
    (fun mode j _ i=>Eventually.of_forall (disk_properties h mode j i).2.1)
    (fun mode j _ i=>(disk_properties h mode j i).2.2.1) t (fun _=>htU) Z
    (fun mode j hj i=>BootstrapChartMaterial.macro_carrier hg mode htH hj i) hsize (Φ (Fin.last n))
    (fun mode=>(hPar mode).1) (fun mode=>(hPar mode).2.1) (fun mode=>(hPar mode).2.2)
  have hEvt:1≤BootstrapQuietOffsetGrowth.coefficient:=by
    unfold BootstrapQuietOffsetGrowth.coefficient HierarchyQuietSelectedNeutralUpperC1.impulseConstant
    linarith only [Real.one_le_exp (by norm_num:(0:ℝ)≤64)]
  have hActual:=(hLower hg hK.1 hl.1 hl.2.1 hu hδ hT hc hΦ hG).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hMean,_,_,_,_,_,_,_,_,hCentered,_⟩:=hG.1.1
  have hScale:=(hsc hg hzero hu hδ ha hk hT hc hΦ).2 (Fin.last n)
  obtain ⟨_,_,_,_,_,_,_,_,v,hv,he,hPay,_⟩:=ReceiverFineSharpImpulse.at_query h3 hl.1 hEnd hEvt
    (zero_le_one.trans hK.1) Ω μ Φ G hJets hMean hCentered hActual (fun j=>(hη.2 j).2.2.le) ht hclock
    (fun mode=>(hPar mode).1) (fun mode=>(hPar mode).2.1) (fun mode=>(hPar mode).2.2)
    (hFine q L T n μ Φ (hrow (Fin.last n))) hScale Z hUpper (hsharp hg hT hc) (show time te (tau q L n) s=t from rfl)
  have hVar (mode:Fin 2):(∑i:Fin 4,variance (μ mode n i t))≤8*C.Crot*(a q L n)^2:=by
    simpa only [show 4*(2*C.Crot)=8*C.Crot by ring] using BootstrapChartMaterial.chart_variance hg mode hn htH
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le mode)
  have hTail:=BootstrapCoarserSourceWeights.both_histories_of_zero hg hzero hu hδ ha hk hl.1 hl.2.1 htH n
  simp only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two] at hTail
  have hPrice:=with_majorant (tinObs:=te) (sObs:=s) (κ:=κ) (Λ:=K.Λ) (Cy:=K.Cy) (Cc:=Cc)
    (zero_le_one.trans hEvt) (Ioo_subset_Icc_self ht) (le_refl (t/tau q L n)) μ Φ G Z hUpper hVar hTail
  exact ⟨hv.congr_deriv he.symm,he.symm ▸ (hPay.trans hPrice)⟩

theorem eventually_on_prefix :
    ∃Cc≥(1:ℝ),∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
        {K:Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n}
        {P ψ:ℝ} {w:VortexState},Regime C B r h H → Prepared h P w ψ → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      ∀te s:ℝ,let t:=time te (tau q L n) s
      t∈Ioo (0:ℝ) T → (∀j:Fin n,t/tau q L j≤K.τStar) →
      let X:=actualImpulse q L te n (canonicalTags h) Φ
      HasDerivAt X (deriv X s) s ∧ ‖deriv X s‖≤Price h C r κ K Cc n Φ G te s := by
  obtain ⟨Cc,hc,f⟩:=eventually_on_prefix_of_zero
  refine ⟨Cc,hc,?_⟩
  intro q h3 C hC
  filter_upwards [f h3 C hC] with L use
  intro H T κ N n hq h hκ K B r Φ G P ψ w hg hp
  exact use hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapSharpImpulseRow
