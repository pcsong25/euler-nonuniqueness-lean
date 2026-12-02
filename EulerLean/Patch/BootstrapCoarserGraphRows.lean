import EulerLean.Patch.BootstrapLowerGraphComparison
import EulerLean.Patch.BootstrapCoarserSourceWeights
import EulerLean.Patch.ActualCoarseGraphPayment

/-! The graph row of (5.10) on every physical subinterval, before and
after an outgoing section. Both complete finer source sums enter with
their original age and a constant uniform in the number of donors. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserGraphRows
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 HierarchyQuietSelectedCommonProjectionsC1 CorrectedEnergyStatic
open ActualCoarseGraphPayment
open scoped ENNReal Topology
open private actual_graph from EulerLean.Patch.HierarchyQuietSelectedLowerGraphSlopeC1

def Price {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (C:BootstrapRegimeGeometry.Constants)
    (r:Reference) (κ:ℝ) (K:Parameters) (Cc:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (t:ℝ) : ℝ :=
  let μ:=canonicalTags h
  let Tail:=BootstrapCoarserSourceWeights.coefficient C r*epsilon q L n*(1+t/tau q L n)^2
  price q L K.Cg K.Cy (1/2) Cc C.Crot n (coordinateMaximum q L κ K.Λ μ n Φ G t)
    ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖ Tail

theorem on_prefix_of_zero :
    ∃Cc≥(1:ℝ),∀{q L H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
      {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
      {K:Parameters} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → K.valid κ →
      Real.log 8≤L → Real.log 2≤3*alpha q*L → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      (∀j:Fin n,T/tau q L j≤K.τStar) →
      let Pgraph:=Price h C r κ K Cc n Φ G
      (∀t∈Ioo (0:ℝ) T,∀(j:Fin n) (i:Fin 4),∀e>0,∀ᶠ v:ℝ in 𝓝[>] 0,
        tau q L n*(graph q L κ K.Λ G j i (t+v)-graph q L κ K.Λ G j i t)/v≤Pgraph t+e) ∧
      ContinuousOn Pgraph (Icc (0:ℝ) T) ∧ ContinuousOn (maximum q L κ K.Λ G) (Icc (0:ℝ) T) ∧
      ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
        IntervalIntegrable (fun t=>Pgraph t/tau q L n) volume a b ∧ maximum q L κ K.Λ G b≤
          maximum q L κ K.Λ G a+∫t in a..b,Pgraph t/tau q L n := by
  obtain ⟨Cc,hCc,hFine⟩:=HierarchyQuietSelectedCoarseSlopeC1.fine_configuration_of_charts
  obtain ⟨_,_,hLower⟩:=BootstrapLowerGraphComparison.projections
  refine ⟨Cc,hCc,?_⟩
  intro q L H T κ N n hq h hκ C B r K Φ G hg hzero hK hl hscale hu hδ ha hk hT hc hΦ hG hclock
  let μ:=canonicalTags h
  let Tail:=fun t:ℝ=>BootstrapCoarserSourceWeights.coefficient C r*epsilon q L n*(1+t/tau q L n)^2
  have hTN:=hT.2.trans hg.2.2.choose_spec.2.1.1.2
  have hn:=(hc.resolve_left (by decide)).1.le
  have hU (mode:Fin 2):=on_unit h hg.1 mode
  obtain ⟨hrow,hClosed,_⟩:=BootstrapNativeParameterJets.on_chart hg hl hscale hu hδ hT hc hΦ
  have hdonor:=hG.1.1.1
  have hcoord:=(hLower hg hK.1 hl hscale hu hδ hT hc hΦ hG).1
  have hF:=hFine q L T n μ Φ (hrow (Fin.last n))
  have hCg:0≤K.Cg:=zero_le_one.trans hK.2.2.2.2.2.2.2.2.2.2.1
  have hGraph:=actual_graph hCg (by norm_num:(0:ℝ)<1/2) hG hcoord
  have hE:=(ActualCoarseCoordinateContinuity.coordinate_maximum zero_lt_one hTN hT.1 hκ
    (fun mode=>(hU mode).1) (fun mode=>(hU mode).2.1)
    (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) 1)
    (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) ⊤)
    (fun _=>N) μ (initial h) (fun mode j _ i=>((hU mode).2.2 j i).1)
    (fun mode j _ i=>(disk_properties h mode j i).1 1) (fun mode j _ i=>(disk_properties h mode j i).2.2.2)
    (fun mode j _ i=>((hU mode).2.2 j i).2.1) Φ G hClosed hdonor hclock).1
  have hVar (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (mode:Fin 2):=BootstrapChartMaterial.chart_variance hg mode hn
    ⟨ht.1.le,ht.2.le.trans hT.2⟩ (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le mode)
  have hVar' (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (mode:Fin 2):
      (∑i:Fin 4,variance (μ mode n i t))≤8*C.Crot*(Scales.a q L n)^2:=by
    simpa only [show 4*(2*C.Crot)=8*C.Crot by ring] using hVar t ht mode
  have hPay (t:ℝ) (ht:t∈Ioo (0:ℝ) T):=BootstrapCoarserSourceWeights.both_histories_of_zero
    hg hzero hu hδ ha hk hl hscale ⟨ht.1.le,ht.2.le.trans hT.2⟩ n
  have hC:Continuous Tail:=by unfold Tail;fun_prop
  have hNN (t:ℝ) (_:t∈Ioo (0:ℝ) T):0≤Tail t:=mul_nonneg (mul_nonneg
    (BootstrapCoarserSourceWeights.positive C r).le (epsilon_pos (L_pos_of_log_eight_le hl) q n).le) (sq_nonneg _)
  refine ⟨?_,ActualCoarseGraphPayment.maximum_integral hg.1 hl hκ (by norm_num) hCg (zero_le_one.trans hK.1)
    (zero_le_one.trans hCc) hg.2.1.1.2.2.2.2.2.2.2.2.1.le (fun _=>N) μ Φ G hGraph hdonor hF hClosed hE hclock
    Tail hC.continuousOn hNN hPay hVar'⟩
  intro t ht j i
  exact ActualCoarseGraphPayment.at_time hg.1 hl (by norm_num) hCg (zero_le_one.trans hK.1)
    (fun _=>N) μ Φ G hGraph hF hclock t ht (hVar' t ht) (hPay t ht) j i

theorem on_prefix :
    ∃Cc≥(1:ℝ),∀{q L H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
      {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
      {K:Parameters} {Φ:Phases n} {G:Graphs n} {P ψ:ℝ} {w:VortexState},
      Regime C B r h H → Prepared h P w ψ → K.valid κ →
      Real.log 8≤L → Real.log 2≤3*alpha q*L → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      (∀j:Fin n,T/tau q L j≤K.τStar) →
      let Pgraph:=Price h C r κ K Cc n Φ G
      (∀t∈Ioo (0:ℝ) T,∀(j:Fin n) (i:Fin 4),∀e>0,∀ᶠ v:ℝ in 𝓝[>] 0,
        tau q L n*(graph q L κ K.Λ G j i (t+v)-graph q L κ K.Λ G j i t)/v≤Pgraph t+e) ∧
      ContinuousOn Pgraph (Icc (0:ℝ) T) ∧ ContinuousOn (maximum q L κ K.Λ G) (Icc (0:ℝ) T) ∧
      ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
        IntervalIntegrable (fun t=>Pgraph t/tau q L n) volume a b ∧ maximum q L κ K.Λ G b≤
          maximum q L κ K.Λ G a+∫t in a..b,Pgraph t/tau q L n := by
  obtain ⟨Cc,hCc,all⟩:=on_prefix_of_zero
  refine ⟨Cc,hCc,?_⟩
  intro q L H T κ N n hq h hκ C B r K Φ G P ψ w hg hp
  exact all hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapCoarserGraphRows
