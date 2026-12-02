import EulerLean.Patch.ActualCoarseAlignedCenterSharpPayment
import EulerLean.Patch.BootstrapCoarserGradientComparison
import EulerLean.Patch.BootstrapCoarserSourceWeights
import EulerLean.Patch.BootstrapQuietOffsetGrowth
import EulerLean.Scales.OutgoingCompanionClockBound

/-! The relative-center row of (5.10) from the original stopped histories.
The cancellation in the common translation is measured at the coarser radius. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAlignedCenterRate
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ConfigurationField
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open HierarchySourceCurrentWeightedDefectC1 ActualCoarseAlignedCenterSharpPayment
open private actual_aligned_mean_weighted_at tail_compare from EulerLean.Patch.ActualCoarseAlignedCenterSharpPayment
open private analyticBound from EulerLean.Patch.BootstrapCoarserGraphHistory

def BoundAtTail {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (C:BootstrapRegimeGeometry.Constants)
    (κ:ℝ) (K:Parameters) (Cf Cc:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (k:Fin n) (t Tail:ℝ) : Prop :=
  let μ:=canonicalTags h
  let y:=fun u=>HierarchyAlignedPositions.alignedCenterDifference L (fun mode j i=>center (μ mode j i u)) n k
  let pn:=fun mode=>actualParameters q L (μ mode) n (Φ (Fin.last n) mode) t
  let p:=positionRatio q L n
  let xi:=p⁻¹ • ((pn 1).2.2-(pn 0).2.2)
  let Cgap:=HierarchyCentroidAverage.hessianConstant (1/8)/4+12/(1/8:ℝ)^3
  HasDerivAt y (deriv y t) t ∧ tau q L n*‖deriv y t‖≤
    price q L analyticBound K.Cg K.Cy K.Cp Cf C.Crot Cc BootstrapQuietOffsetGrowth.coefficient Cgap
      n k (coordinateMaximum q L κ K.Λ μ n Φ G t) ‖pn 1-pn 0‖ ‖xi‖ Tail

def Bound {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (C:BootstrapRegimeGeometry.Constants)
    (r:Reference) (κ:ℝ) (K:Parameters) (Cf Cc:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (k:Fin n) (t:ℝ) : Prop :=
  let μ:=canonicalTags h
  let y:=fun u=>HierarchyAlignedPositions.alignedCenterDifference L (fun mode j i=>center (μ mode j i u)) n k
  let pn:=fun mode=>actualParameters q L (μ mode) n (Φ (Fin.last n) mode) t
  let p:=positionRatio q L n
  let xi:=p⁻¹ • ((pn 1).2.2-(pn 0).2.2)
  let Cgap:=HierarchyCentroidAverage.hessianConstant (1/8)/4+12/(1/8:ℝ)^3
  let Tail:=BootstrapCoarserSourceWeights.coefficient C r*epsilon q L n*(1+t/tau q L n)^2
  HasDerivAt y (deriv y t) t ∧ tau q L n*‖deriv y t‖≤
    price q L analyticBound K.Cg K.Cy K.Cp Cf C.Crot Cc BootstrapQuietOffsetGrowth.coefficient Cgap
      n k (coordinateMaximum q L κ K.Λ μ n Φ G t) ‖pn 1-pn 0‖ ‖xi‖ Tail

theorem eventually_on_prefix_with_tail :
    ∃Cf≥(1:ℝ),∃Cc≥(1:ℝ),∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
        {K:Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      ∀k:Fin n,∀t∈Ioo (0:ℝ) T,(∀j:Fin n,t/tau q L j≤K.τStar) → ∀Tail:ℝ,
      ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n (canonicalTags h) 16 96≤Tail →
      BoundAtTail h C κ K Cf Cc n Φ G k t Tail := by
  obtain ⟨Cf,hCf,hpaid⟩:=BootstrapCoarserGradientComparison.eventually_on_prefix
  obtain ⟨Cc,hCc,hfine⟩:=HierarchyQuietSelectedCoarseSlopeC1.fine_configuration_of_charts
  obtain ⟨_,_,hLower⟩:=BootstrapLowerGraphComparison.projections
  refine ⟨Cf,hCf,Cc,hCc,?_⟩
  intro q h3 C hC
  filter_upwards [eventually_scale_admissible h3,SourceEtaSmall.eventually_all_small h3 zero_lt_one,
    hpaid h3] with L hl hη hpaid
  intro H T κ N n hq h hκ K B r Φ G hg hzero hK hu hδ ha hk hT hc hΦ hG k t ht hclock Tail hTail
  let μ:=canonicalTags h
  let p:=positionRatio q L n
  let pn:=fun mode=>actualParameters q L (μ mode) n (Φ (Fin.last n) mode) t
  let xi:=p⁻¹ • ((pn 1).2.2-(pn 0).2.2)
  let E:=coordinateMaximum q L κ K.Λ μ n Φ G t
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Cgap:=HierarchyCentroidAverage.hessianConstant (1/8)/4+12/(1/8:ℝ)^3
  let Ce:=BootstrapQuietOffsetGrowth.coefficient
  have hn:=(hc.resolve_left (by decide)).1.le
  have ht':=Ioo_subset_Icc_self ht
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1.le,ht.2.le.trans hT.2⟩
  have ht1:=htH.2.trans hg.2.2.choose_spec.2.1.1.2
  have hL0:=(L_pos_of_log_eight_le hl.1).le
  have hrow:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ).1
  have hnP (mode:Fin 2):=(hrow (Fin.last n) t ht' mode).2
  have hkP (mode:Fin 2):=(hrow k.castSucc t ht' mode).2
  have hActual:=(hLower hg hK.1 hl.1 hl.2 hu hδ hT hc hΦ hG).1
  have hGrad:=hpaid hg hK hu hδ hT hc hΦ hG
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hAligned,_⟩:=hG.1.1
  obtain ⟨hy,_,_,_,hcp,_,_,_,_,_,hgC,_⟩:=hK
  have hM:0≤analyticBound:=by norm_num [analyticBound]
  have hVar (mode:Fin 2):∑i:Fin 4,variance (μ mode n i t)≤8*C.Crot*(a q L n)^2:=by
    simpa only [show 4*(2*C.Crot)=8*C.Crot by ring] using BootstrapChartMaterial.chart_variance hg mode hn htH
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le mode)
  have hV:V≤16*C.Crot:=by
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hQ:Q≤4*Cc*‖pn 1-pn 0‖:=(hfine q L T n μ Φ (hrow (Fin.last n)) t ht').2.2.2.2.2.2
  have hp0:0<p:=positionRatio_pos q L n
  have hτ:=tau_pos q L n
  have hp1:p≤1:=(positionRatio_le_one_eighth h3 hl.1 n).trans (by norm_num)
  have hpt:p*(t/tau q L n)≤1:=by
    rw [←mul_div_assoc]
    apply (div_le_one hτ).mpr
    exact (mul_le_of_le_one_right hp0.le ht1).trans (ActualCoarseFineObserverSharpPayment.positionRatio_le_tau h3 hL0 n)
  have hquiet:‖(pn 0).2.2‖≤Ce*p^2:=by
    have hqv:=BootstrapQuietOffsetGrowth.on_chart_of_zero hg hzero hu hδ ha hk hl.1 hl.2 hn htH
    have hc0:0≤Ce:=BootstrapQuietOffsetGrowth.coefficient_pos.le
    exact hqv.trans ((by ring:p*(Ce*p^2)*(t/tau q L n)=Ce*p^2*(p*(t/tau q L n))).le.trans
      (mul_le_of_le_one_right (mul_nonneg hc0 (sq_nonneg p)) hpt))
  have hdif:‖(pn 1).2.2-(pn 0).2.2‖≤p*‖xi‖:=by
    have he:p • xi=(pn 1).2.2-(pn 0).2.2:=by simp only [xi,smul_smul,mul_inv_cancel₀ hp0.ne',one_smul]
    rw [←he,norm_smul,Real.norm_eq_abs,abs_of_pos hp0]
  have hR:R L n≤R L k:=by
    unfold R
    apply Real.exp_le_exp.mpr
    have hkn:(k:ℝ)≤(n:ℝ):=Nat.cast_le.mpr k.isLt.le
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hkn 2) (neg_nonpos.mpr hL0)
  have hA:=OutgoingCompanionClockBound.bound h3 hL0 n
  have hvNonneg (mode:Fin 2) (j:ℕ) (_hj:j≤N) (i:Fin 4):0≤variance (μ mode j i t):=by
    apply integral_nonneg_of_ae
    exact Eventually.of_forall fun x=>mul_nonneg ((disk_properties h mode j i).2.1 _) (sq_nonneg _)
  obtain ⟨hb0,hb8⟩:=tail_compare (q:=q) (L:=L) (fun _=>N) n μ hvNonneg
  have hCv:=hC.2.2.2.2.2.2.2.2.1.le
  have hAligned':HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData (1/8) q L T κ K.Λ ((1/2:ℝ)/4)
      analyticBound K.Cg (1/2) K.τStar K.Cp (fun _=>N) strength μ n G:=by
    simpa only [show (1/2:ℝ)/4=1/8 by norm_num] using hAligned
  have hRaw:=actual_aligned_mean_weighted_at (cGap:=1/8) (τStar:=K.τStar) (κ:=κ) (Λ:=K.Λ)
    (M:=analyticBound) (C:=K.Cg) (Cp:=K.Cp) (Cy:=K.Cy) (Cfine:=Cf) (Cphase:=K.Cphase)
    (Ccompare:=HierarchyMatchedLowerCoordinatePhaseC1.comparisonConstant K.Cy K.Cphase) h3 hl.1 hl.2 (zero_le_one.trans hy) hM (zero_le_one.trans hgC)
    hcp.le (fun j=>(hη.2 j).2.2.le) (fun _=>N) μ Φ G hAligned' hActual hGrad k t ht hclock
    (fun mode=>(hkP mode).1) (fun mode=>(hkP mode).2.1) (fun mode=>(hkP mode).2.2)
    (fun mode=>(hnP mode).1) (fun mode=>(hnP mode).2.1) (fun mode=>(hnP mode).2.2)
  have hnum:=scalar_payment (Cevt:=Ce) (Cgap:=Cgap) (x:=tau q L n/tau q L k)
    (y:=tau q L n*Scales.h L^beta q) (z:=eta q L k) (r:=positionRatio q L k) (p:=p)
    (a:=d q L n/R L k) (e:=eta q L n) (E:=E) (F:=‖pn 1-pn 0‖) (Xi:=‖xi‖) (D:=‖(pn 1).2.2-(pn 0).2.2‖)
    (w:=‖(pn 0).2.2‖) (Q:=Q) (V:=V) (B8:=ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n μ 8 32)
    hM (zero_le_one.trans hgC) (zero_le_one.trans hy) hcp.le (zero_le_one.trans hCf) hCv (zero_le_one.trans hCc)
    (by norm_num [Cgap,HierarchyCentroidAverage.hessianConstant]) (div_pos hτ (tau_pos q L k)).le ⟨hA.1.le,hA.2⟩
    ⟨(eta_pos q L k).le,(hη.2 k).2.2.le⟩ ⟨(positionRatio_pos q L k).le,(positionRatio_le_one_eighth h3 hl.1 k).trans (by norm_num)⟩
    ⟨hp0.le,hp1⟩ ⟨(div_pos (d_pos q L n) (R_pos L k)).le,div_le_div_of_nonneg_left (d_pos q L n).le (R_pos L n) hR⟩
    (by unfold E coordinateMaximum;positivity) (norm_nonneg _) (norm_nonneg _) hdif ⟨norm_nonneg _,hquiet⟩ hQ hV hb0
  have hnum':=hnum.trans (show _≤price q L analyticBound K.Cg K.Cy K.Cp Cf C.Crot Cc Ce Cgap n k E ‖pn 1-pn 0‖ ‖xi‖ Tail by
    unfold price
    linarith only [mul_le_mul_of_nonneg_left hTail (zero_le_one.trans hgC),hb8.trans hTail])
  simp only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two,HierarchyQuietSelectedNeutralUpperC1.impulse,
    HierarchyQuietSelectedNeutralUpperC1.groupedCost,price,E,p,pn,Q,V,Cgap,xi,add_assoc] at hnum'
  have hB:=hRaw.2.2
  simp only [add_assoc] at hB
  have hAt:=hAligned rfl k t ht hclock (fun mode=>actualParameters q L (μ mode) k (Φ k.castSucc mode) t) pn
    (fun mode=>(hkP mode).1) (fun mode=>(hkP mode).2.1) (fun mode=>(hkP mode).2.2)
    (fun mode=>(hnP mode).1) (fun mode=>(hnP mode).2.1) (fun mode=>(hnP mode).2.2)
  dsimp only [BoundAtTail]
  refine ⟨hAt.2.2.1.differentiableAt.hasDerivAt,?_⟩
  have hid:=hAt.2.2.1.deriv
  rw [hid]
  have hScaled:=hB.trans hnum'
  rw [hAt.2.2.2.1.deriv,norm_smul,Real.norm_of_nonneg (div_pos hτ (R_pos L k)).le] at hScaled
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (R_pos L k).le)]
  simpa only [price,Ce,μ,add_assoc,div_eq_mul_inv,mul_assoc] using hScaled

theorem eventually_on_prefix_of_zero :
    ∃Cf≥(1:ℝ),∃Cc≥(1:ℝ),∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
        {K:Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      ∀k:Fin n,∀t∈Ioo (0:ℝ) T,(∀j:Fin n,t/tau q L j≤K.τStar) → Bound h C r κ K Cf Cc n Φ G k t := by
  obtain ⟨Cf,hf,Cc,hc,rate⟩:=eventually_on_prefix_with_tail
  refine ⟨Cf,hf,Cc,hc,?_⟩
  intro q h3 C hC
  filter_upwards [rate h3 C hC,eventually_scale_admissible h3] with L use hl
  intro H T κ N n hq h hκ K B r Φ G hg hzero hK hu hδ ha hk hT hchart hΦ hG k t ht hclock
  exact use hg hzero hK hu hδ ha hk hT hchart hΦ hG k t ht hclock _
    (BootstrapCoarserSourceWeights.both_histories_of_zero hg hzero hu hδ ha hk hl.1 hl.2
      ⟨ht.1.le,ht.2.le.trans hT.2⟩ n)

theorem eventually_on_prefix :
    ∃Cf≥(1:ℝ),∃Cc≥(1:ℝ),∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
        {K:Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n}
        {P ψ:ℝ} {w:VortexState},Regime C B r h H → Prepared h P w ψ → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      ∀k:Fin n,∀t∈Ioo (0:ℝ) T,(∀j:Fin n,t/tau q L j≤K.τStar) → Bound h C r κ K Cf Cc n Φ G k t := by
  obtain ⟨Cf,hf,Cc,hc,rate⟩:=eventually_on_prefix_of_zero
  refine ⟨Cf,hf,Cc,hc,?_⟩
  intro q h3 C hC
  filter_upwards [rate h3 C hC] with L use
  intro H T κ N n hq h hκ K B r Φ G P ψ w hg hp
  exact use hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapAlignedCenterRate
