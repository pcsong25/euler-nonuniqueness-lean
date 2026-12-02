import EulerLean.Patch.BootstrapCommonGraphs
import EulerLean.Patch.BootstrapReceiverUpperColumns
import EulerLean.Patch.BootstrapReceiverTriangularResidual
import EulerLean.Patch.BootstrapPhysicalComparison

/-! The native pointwise comparison and three signed companion error bounds
through the original chart, with one radius and the supplied physical phase/graph paths. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReceiverTriangularBounds
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchySourceCurrentWeightedDefectC1
open SelectedFineTriangularWeightedRemainderHelper SelectedFinePhaseComparisonHelper ReceiverFineResidualPrice
open BootstrapReceiverTriangularResidual
open private exists_coarse_internal_quadratic_payment from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

def Auxiliary {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (B:BootstrapRegimeComparison.Constants)
    (M:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s:ℝ) : Prop :=
  let τ:=tau q L n
  let t:=time te τ s
  let μ:=canonicalTags h
  let Ω:=fun b=>(h.evolution b).vorticity
  let p:=fun b=>actualParameters q L (μ b) n (Φ (Fin.last n) b) t
  let x:=positionRatio q L n
  let age:=t/τ
  let X:=‖x⁻¹ • ((p 1).2.2-(p 0).2.2)‖
  let E:=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t
  let P:=BootstrapTriangularPrice.feedback (ReferenceBox.width q L n) x BootstrapQuietOffsetGrowth.coefficient
    age X ‖p 1-p 0‖ E (eta q L n)
  let RS:=shapeTerms q L t n N Ω μ Φ
  let RP:=phaseTerms q L t n N Ω μ Φ
  |stableCorrection (p 1) (p 0)+RS.1.2.2|+|RS.1.1|+|RP.1|≤M*(P+epsilon q L n*(1+age)^4)

theorem eventually_on_charts_ordered {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q →
      ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Mc≥(1:ℝ),∃Mr≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,B.admissible → B.κ=κ → B.Λ=K.Λ → ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
        {Φ:Phases n} {G:Graphs n},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
        T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T →
        ∀te s:ℝ,let t:=time te (tau q L n) s
        t∈Ioo (0:ℝ) T → GraphData B h n G t →
        BootstrapPhysicalComparison.Estimate h B Mc n Φ G te s ∧ Auxiliary h B Mr n Φ G te s := by
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have hK:=BootstrapCommonGraphs.valid hκ hκmax
  obtain ⟨Cs,hCs,hpro⟩:=BootstrapLowerGraphComparison.projections
  obtain ⟨Cf,hCf,hJac⟩:=exists_shape_jacobian_bounds
  obtain ⟨Ccentral,Cq,Cp,hcentral,hCq,hCp,hStatic⟩:=exists_coarse_internal_quadratic_payment
  dsimp only
  intro q h3 C r hr hcs hu hδ ha hk
  obtain ⟨_,_,Cscaled,_,hscaled⟩:=BootstrapQuadraticComparison.eventually_all_of_zero h3
  obtain ⟨U,hU,hupper⟩:=BootstrapReceiverUpperColumns.eventually_on_chart h3 hr hu hδ ha hk
  have hv:=hr.1.2.2.2.2.2.2.2.2.1.le
  have hcv:0<C.CV:=hr.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Mc,hMc,hcmp⟩:=MaterialReceiverComparisonBound.exists_bound (B:=C.BRef) hCf.le hCq.le hCs.le
    BootstrapQuietOffsetGrowth.coefficient_pos.le (zero_le_one.trans hK.1) hv
  obtain ⟨Mr,hMr,haux⟩:=BootstrapReceiverTriangularResidual.exists_bound hCf.le hCq.le hCs.le hCp.le hK.2.1.le
    BootstrapQuietOffsetGrowth.coefficient_pos.le (zero_le_one.trans hK.1) hv (mul_nonneg (by norm_num:(0:ℝ)≤2) hcv.le)
    (zero_le_one.trans hU)
  refine ⟨Mc,hMc,Mr,hMr,?_⟩
  intro B hB hw hΛ
  have hCsched:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  have hValid:=hK
  obtain ⟨_,_,_,_,_,_,_,_,hτStar,_,_,hJ,_⟩:=hValid
  filter_upwards [BootstrapCommonGraphs.histories hκ hκmax h3 C hr.1 hcs hu hδ ha hk,hscaled,hupper,eventually_scale_admissible h3,
    BootstrapFinePatchResidual.eventually_all h3 C hr.1 (hcs.le.trans (by norm_num)) hu hδ,
    BootstrapCoarserClock.eventually_short h3 C B hCsched hτStar,
    BootstrapCoarserGraphIdentification.eventually_cap h3 hJ] with L hgraph hsc hupper hl hpatch hclock hcap
  intro N n hq h H T Φ G hg hz hT hc hΦ te s ht hG
  let t:=time te (tau q L n) s
  let μ:=canonicalTags h
  let Ω:=fun mode=>(h.evolution mode).vorticity
  let p:=fun mode=>actualParameters q L (μ mode) n (Φ (Fin.last n) mode) t
  have hn:=((hc.resolve_left (by decide)).1).le
  have htH:t∈Ioo (0:ℝ) H:=⟨ht.1,ht.2.trans_le hT.2⟩
  have htU:t∈Icc (0:ℝ) 1:=⟨ht.1.le,htH.2.le.trans hg.2.2.choose_spec.2.1.1.2⟩
  obtain ⟨G₀,hG₀⟩:=hgraph hg (ht.1.trans ht.2) hT.2 hc
  have hshort (j:Fin n):t/tau q L j≤K.τStar:=(hclock hg hT hc j j.isLt t (Ioo_subset_Icc_self ht)).le
  obtain ⟨rows,_,jets⟩:=BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ
  have hpar (b:Fin 2):=(rows (Fin.last n) t (Ioo_subset_Icc_self ht) b).2
  have hct:=BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le
  obtain ⟨hPatch,hVar⟩:=hpatch hg htH (hct 1)
  obtain ⟨hcoord,hshape⟩:=hpro hg hK.1 hl.1 hl.2 hu hδ hT hc hΦ hG₀
  have hs:=(hsc hg hz hu hδ ha hk hT hc hΦ).2 (Fin.last n)
  obtain ⟨_,_,_,_,_,_,hsp⟩:=weighted_remainder_at hCf hJac hCq.le (L_pos_of_log_eight_le hl.1).le hStatic hn
    Ω μ Φ G₀ jets hs hshape hPatch ht (show time te (tau q L n) s=t from rfl) hshort hpar
  obtain ⟨_,_,_,_,_,_,hph⟩:=fine_phase_comparison_at hCp.le (L_pos_of_log_eight_le hl.1).le hStatic hn
    Ω μ Φ G₀ jets hs hshape hcoord hPatch ht (show time te (tau q L n) s=t from rfl) hshort hpar
  have hb:=((hg.2.2.choose_spec.2.1.2.2 0 n hn t (Ioo_subset_Icc_self htH)).2.2.2.2.1 (hct 0))
  have hQu:|(p 0).1.2.1|≤|C.BRef| *ReferenceBox.width q L n:=by
    rw [show p 0=actualParameters q L (tags h 0) n (Φ (Fin.last n) 0) t from BootstrapCoarserParameterFlow.parameters_eq h h3 htU 0 n _]
    change |ActualSaddle.U (axes q L n (tags h 0) t).1.1 (axes q L n (tags h 0) t).1.2|≤_
    rw [←hb.1.2.1,abs_of_pos hr.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hb.2.2.2.2.1 rfl
  have hQv:|(p 0).1.2.2|≤(2*C.CV)*ReferenceBox.width q L n:=by
    rw [show p 0=actualParameters q L (tags h 0) n (Φ (Fin.last n) 0) t from BootstrapCoarserParameterFlow.parameters_eq h h3 htU 0 n _]
    change |ActualSaddle.V (axes q L n (tags h 0) t).1.1 (axes q L n (tags h 0) t).1.2|≤_
    rw [←hb.1.2.2.1]
    exact hb.2.1
  have h1:=hcmp q L κ K.Λ te s n N Ω μ Φ G₀ ht.1.le (fun b=>(hpar b).1) hQu hVar hsp
  have h2:=haux Ω μ Φ G₀ ht.1.le (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
    (fun b=>(hpar b).1) hQv hVar hsp hph (by simpa only [mul_assoc] using hupper hg hz hn hT hc hΦ (Ioo_subset_Icc_self ht))
  have hmax:=BootstrapCoarserGraphIdentification.maximum_eq h3 hG₀ (Ioo_subset_Icc_self ht) htU.2 hw hG
    (fun j=>hcap j) hshort Φ K.Λ
  dsimp only [BootstrapPhysicalComparison.Estimate,Auxiliary]
  rw [hΛ,←hmax]
  exact ⟨h1,h2⟩

theorem eventually_on_charts {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q →
      ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → ∀(B:BootstrapRegimeComparison.Constants),
      B.admissible → C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      B.κ=κ → B.Λ=K.Λ →
      ∃Mc≥(1:ℝ),∃Mr≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
        {Φ:Phases n} {G:Graphs n},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
        T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T →
        ∀te s:ℝ,let t:=time te (tau q L n) s
        t∈Ioo (0:ℝ) T → GraphData B h n G t →
        BootstrapPhysicalComparison.Estimate h B Mc n Φ G te s ∧ Auxiliary h B Mr n Φ G te s := by
  dsimp only
  intro q h3 C r hr B hB hcs hu hδ ha hk hw hΛ
  obtain ⟨Mc,hMc,Mr,hMr,bound⟩:=eventually_on_charts_ordered hκ hκmax h3 C r hr hcs hu hδ ha hk
  exact ⟨Mc,hMc,Mr,hMr,bound B hB hw hΛ⟩

end EulerLean.Patch.BootstrapReceiverTriangularBounds
