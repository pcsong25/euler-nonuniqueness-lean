import EulerLean.Patch.BootstrapCoarserMaximumSlope
import EulerLean.Patch.BootstrapCoarserEnvelope

/-! Right derivative of the entire coarser discrepancy on the original
histories. A majorant of both physical moment sums can be chosen at the
observation time, also on the original interval preceding donor exit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserMaximumRate
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ConfigurationField
open SourceNormalizationJetsC1 BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open BootstrapCoarserEnvelope
open scoped Topology
open private actual_graph from EulerLean.Patch.HierarchyQuietSelectedLowerGraphSlopeC1

def BoundAtTail {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (κ Λ M:ℝ)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (t Tail:ℝ) : Prop :=
  let μ:=canonicalTags h
  let E:=coordinateMaximum q L κ Λ μ n Φ G
  let D:=actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t
  let Xi:=‖(positionRatio q L n)⁻¹ • D.2.2‖
  ∀ε>0,∀ᶠv:ℝ in 𝓝[>] 0,(E (t+v)-E t)/v ≤M*envelope q L n (E t) ‖D‖ Xi Tail/tau q L n+ε

theorem eventually_on_prefix :
    ∃M:Parameters→ℝ→ℝ,(∀K V,1≤M K V) ∧ ∀{q:ℝ},3≤q → ∀C:BootstrapRegimeGeometry.Constants,C.positive →
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
      {K:Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      (∀k:Fin n,T/tau q L k≤K.τStar) → ∀t∈Ioo (0:ℝ) T,∀Tail≥(0:ℝ),
      ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n (canonicalTags h) 16 96≤Tail →
      BoundAtTail h κ K.Λ (M K C.Crot) n Φ G t Tail := by
  obtain ⟨Cf,_,Cc,_,centerRate⟩:=BootstrapAlignedCenterRate.eventually_on_prefix_with_tail
  obtain ⟨P,_,parameterRate⟩:=BootstrapCoarserParameterRate.eventually_on_prefix
  obtain ⟨Cg,_,fine⟩:=HierarchyQuietSelectedCoarseSlopeC1.fine_configuration_of_charts
  obtain ⟨_,_,lower⟩:=BootstrapLowerGraphComparison.projections
  let M (K:Parameters) (V:ℝ):=coefficient K Cf Cc Cg V (P K V)
  refine ⟨M,fun _ _=>coefficient_ge_one ..,?_⟩
  intro q h3 C hC
  filter_upwards [centerRate h3 C hC,parameterRate h3 C hC,eventually_scale_admissible h3] with L cRate pRate hl
  intro H T κ N n hq h hκ K B r Φ G hg hzero hK hu hδ ha hk hT hc hΦ hG hclock t ht Tail ht0 hTail
  let μ:=canonicalTags h
  let τ:=tau q L n
  let E:=coordinateMaximum q L κ K.Λ μ n Φ G
  let D:=actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t
  let p:=positionRatio q L n
  let Xi:=‖p⁻¹ • D.2.2‖
  let V:=envelope q L n (E t) ‖D‖ Xi Tail
  have hE:0≤E t:=by unfold E coordinateMaximum;positivity
  have hp:0≤p:=(positionRatio_pos q L n).le
  have hV:0≤V:=by
    have hx:0≤Xi:=norm_nonneg _
    have hA:0≤τ*Scales.h L^beta q:=mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
    dsimp only [V,envelope]
    positivity [outer_nonneg q L n,(positionRatio_pos q L n).le]
  have hprices (j:Fin n):=rows h3 hl.1 n j K Cf Cc Cg C.Crot (P K C.Crot) hE (norm_nonneg D)
    (show 0≤Xi from norm_nonneg _) ht0
  have hnow (k:Fin n):t/tau q L k≤K.τStar:=
    (div_le_div_of_nonneg_right ht.2.le (tau_pos q L k).le).trans (hclock k)
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1.le,ht.2.le.trans hT.2⟩
  have hn:=(hc.resolve_left (by decide)).1.le
  have hVb (mode:Fin 2):∑i:Fin 4,variance (μ mode n i t)≤8*C.Crot*(Scales.a q L n)^2:=by
    simpa only [show 4*(2*C.Crot)=8*C.Crot by ring] using BootstrapChartMaterial.chart_variance hg mode hn htH
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le mode)
  have hrows:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ).1
  have hy:=zero_le_one.trans hK.1
  have hCg:=zero_le_one.trans hK.2.2.2.2.2.2.2.2.2.2.1
  have hcoords:=(lower hg hK.1 hl.1 hl.2 hu hδ hT hc hΦ hG).1
  have hgraph:=actual_graph hCg (by norm_num:(0:ℝ)<1/2) hG hcoords
  have hFine:=fine q L T n μ Φ (hrows (Fin.last n))
  have htime:time t τ 0=t:=by rw [time,mul_zero,add_zero]
  apply BootstrapCoarserMaximumSlope.at_time μ Φ G (mul_nonneg (zero_le_one.trans (coefficient_ge_one ..)) hV)
  · intro j
    have out:=cRate hg hzero hK hu hδ ha hk hT hc hΦ hG j t ht hnow Tail hTail
    exact ⟨out.1,out.2.trans (hprices j).1⟩
  · intro j
    dsimp only
    intro e he
    have out:=pRate hg hK hu hδ hT hc hΦ hG j t 0 (htime.symm ▸ ht)
      (fun k=>by rw [htime];exact hnow k) Tail ht0 (htime.symm ▸ hTail)
    have slopes:=out.2.2 e he
    simp only [time,zero_add,mul_zero,add_zero] at slopes
    filter_upwards [slopes] with v hv
    exact hv.le.trans (add_le_add (hprices j).2.1 le_rfl)
  · intro j i e he
    have slopes:=ActualCoarseGraphPayment.at_time h3 hl.1 (by norm_num:(0:ℝ)<1/2) hCg hy (fun _=>N)
      μ Φ G hgraph hFine hclock t ht hVb hTail j i e he
    filter_upwards [slopes] with v hv
    exact hv.trans (add_le_add (hprices j).2.2 le_rfl)

end EulerLean.Patch.BootstrapCoarserMaximumRate
