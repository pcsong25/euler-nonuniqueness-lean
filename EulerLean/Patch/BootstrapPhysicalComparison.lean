import EulerLean.Patch.BootstrapLowerGraphComparison
import EulerLean.Patch.BootstrapQuadraticComparison
import EulerLean.Patch.BootstrapFinePatchResidual
import EulerLean.Patch.MaterialReceiverComparisonBound

/-! The four-term estimate (5.20) on the two original material charts.
Its coarser maximum uses the phases and physical disks of Definition 4.1. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPhysicalComparison
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCoarseComparisonC1
open SelectedFineTriangularWeightedRemainderHelper SourceNormalizationJetsC1
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology
open private exists_coarse_internal_quadratic_payment from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

def Estimate {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (B:BootstrapRegimeComparison.Constants)
    (M:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s:ℝ) : Prop :=
  let τ:=tau q L n
  let t:=time te τ s
  let μ:=canonicalTags h
  let φ:=Φ (Fin.last n)
  let p:=fun mode=>actualParameters q L (μ mode) n (φ mode) t
  let x:=positionRatio q L n
  let age:=t/τ
  let E:=‖p 1-p 0‖+coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t
  let X:=‖x⁻¹ • ((p 1).2.2-(p 0).2.2)‖
  |MaterialReceiverExpandingEquation.comparison q L te n (fun mode=>(h.evolution mode).vorticity) μ φ s| ≤
    M*(ReferenceBox.width q L n*(1+age)*E+
      x^2*(BootstrapQuietOffsetGrowth.coefficient*x^2*age*X+X^2)+(eta q L n)^2)

theorem eventually_on_charts_of_zero {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q→
      ∀(C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants),
      C.positive → B.admissible → C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∃M≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
        {r:Reference},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
        T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        ∀(Φ:Phases n),PhaseData h n Φ T → ∀(G:Graphs n) (te s:ℝ),
        let t:=time te (tau q L n) s
        t∈Ioo (0:ℝ) T → GraphData B h n G t → Estimate h B M n Φ G te s := by
  obtain ⟨K,hK,hgraph⟩:=eventually_histories hκ hκmax
  obtain ⟨Cs,hCs,hProjections⟩:=BootstrapLowerGraphComparison.projections
  obtain ⟨Cf,hCf,hJac⟩:=exists_shape_jacobian_bounds
  obtain ⟨Ccentral,Cq,Cp,hcentral,hCq,hCp,hStatic⟩:=exists_coarse_internal_quadratic_payment
  refine ⟨K,hK,?_⟩
  intro q h3 C B hC hB hcs hu hδ ha hk hw hΛ
  obtain ⟨_,_,Cscaled,_,hscaled⟩:=BootstrapQuadraticComparison.eventually_all_of_zero h3
  obtain ⟨M,hM,hbound⟩:=MaterialReceiverComparisonBound.exists_bound (B:=C.BRef) hCf.le hCq.le hCs.le
    BootstrapQuietOffsetGrowth.coefficient_pos.le (zero_le_one.trans hK.1) hC.2.2.2.2.2.2.2.2.1.le
  obtain ⟨hCy,_,_,_,_,_,_,_,hτStar,_,_,hJ,_⟩:=hK
  have hsched:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hC.2.2.2.2.2.2.2.1.le
  refine ⟨M,hM,?_⟩
  filter_upwards [hgraph h3 C hC hcs hu hδ ha hk,hscaled,eventually_scale_admissible h3,
    BootstrapFinePatchResidual.eventually_all h3 C hC (hcs.le.trans (by norm_num)) hu hδ,
    BootstrapCoarserClock.eventually_short h3 C B hsched hτStar,
    BootstrapCoarserGraphIdentification.eventually_cap h3 hJ] with L hgraph hsc hl hpatch hclock hcap
  intro N n hq h H T r hg hzero hT hc Φ hΦ G te s t ht hG
  let μ:=canonicalTags h
  let Ω:=fun mode=>(h.evolution mode).vorticity
  have hn:=((hc.resolve_left (by decide)).1).le
  have htH:t∈Ioo (0:ℝ) H:=⟨ht.1,ht.2.trans_le hT.2⟩
  have htU:t∈Icc (0:ℝ) 1:=⟨ht.1.le,htH.2.le.trans hg.2.2.choose_spec.2.1.1.2⟩
  obtain ⟨G₀,hG₀⟩:=hgraph hg (ht.1.trans ht.2) hT.2 hc
  have hshort (j:Fin n):t/tau q L j≤K.τStar:=(hclock hg hT hc j j.isLt t (Ioo_subset_Icc_self ht)).le
  obtain ⟨rows,_,jets⟩:=BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ
  have hPar (mode:Fin 2):=(rows (Fin.last n) t (Ioo_subset_Icc_self ht) mode).2
  have hct:=BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le
  obtain ⟨hPatch,hVar⟩:=hpatch hg htH (hct 1)
  have hLo:=(hProjections hg hCy hl.1 hl.2 hu hδ hT hc hΦ hG₀).2
  have hSc:=(hsc hg hzero hu hδ ha hk hT hc hΦ).2 (Fin.last n)
  have hf:=(weighted_remainder_at hCf hJac hCq.le (L_pos_of_log_eight_le hl.1).le hStatic hn Ω μ Φ G₀
    jets hSc hLo hPatch ht (show time te (tau q L n) s=t from rfl) hshort hPar).2.2.2.2.2.2
  have hb:=((hg.2.2.choose_spec.2.1.2.2 0 n hn t (Ioo_subset_Icc_self htH)).2.2.2.2.1 (hct 0))
  have hQuiet:|(actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).1.2.1|≤|C.BRef| * ReferenceBox.width q L n:=by
    rw [BootstrapCoarserParameterFlow.parameters_eq h h3 htU]
    change |ActualSaddle.U (axes q L n (tags h 0) t).1.1 (axes q L n (tags h 0) t).1.2|≤_
    rw [←hb.1.2.1,abs_of_pos hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hb.2.2.2.2.1 rfl
  have hprice:=hbound q L κ K.Λ te s n N Ω μ Φ G₀ ht.1.le (fun mode=>(hPar mode).1) hQuiet hVar hf
  have hmax:=BootstrapCoarserGraphIdentification.maximum_eq h3 hG₀ (Ioo_subset_Icc_self ht) htU.2 hw hG
    (fun j=>hcap j) hshort Φ K.Λ
  dsimp only [Estimate]
  rw [hΛ,←hmax]
  exact hprice

theorem eventually_on_charts {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q→
      ∀(C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants),
      C.positive → B.admissible → C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∃M≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
        {r:Reference} {P ψ:ℝ} {v:VortexState},Regime C B r h H → Prepared h P v ψ →
        T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        ∀(Φ:Phases n),PhaseData h n Φ T → ∀(G:Graphs n) (te s:ℝ),
        let t:=time te (tau q L n) s
        t∈Ioo (0:ℝ) T → GraphData B h n G t → Estimate h B M n Φ G te s := by
  obtain ⟨K,hK,all⟩:=eventually_on_charts_of_zero hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C B hC hB hcs hu hδ ha hk hw hΛ
  obtain ⟨M,hM,hpoint⟩:=all h3 C B hC hB hcs hu hδ ha hk hw hΛ
  refine ⟨M,hM,?_⟩
  filter_upwards [hpoint] with L useAt
  intro N n hq h H T r P ψ v hg hp
  exact useAt hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapPhysicalComparison
