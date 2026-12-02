import EulerLean.Patch.BootstrapCoarserGradientComparison

/-! Common-field and material-patch terms in the coarser shape, phase and
offset equations on the original two physical histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserProjectionRows
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchyQuietSelectedCoarseComparisonC1 SourceNormalizationJetsC1
open FullChartSmooth SourcePhaseProjection
open scoped ENNReal Topology
open private analyticBound from EulerLean.Patch.BootstrapCoarserGraphHistory
open private raw_from_donors coordinate_payment from EulerLean.Patch.HierarchyQuietSelectedCommonLowerJetsC1
open private exists_common_shape_projection exists_common_phase_projection offset_projection_payment projected_smul
  exists_global_shape_patch coarse_patch_payment from EulerLean.Patch.HierarchyQuietSelectedCommonProjectionsC1
open private coarse_phase_patch_payment from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

theorem eventually_on_prefix :
    ∃Cs>0,∃Cp>0,∃Ca≥(1:ℝ),∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
        {K:BootstrapCoarserGraphHistory.Parameters} {B:BootstrapRegimeComparison.Constants}
        {r:Reference} {Φ:Phases n} {G:Graphs n},Regime C B r h H → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      let μ:=canonicalTags h
      CoordinateCommonReceiverData q L T κ K.Λ K.τStar K.Cy strength μ n Φ G ∧
      CommonProjectionData Cs Cp q L T κ K.Λ K.τStar K.Cy strength μ n Φ G ∧
      CoarseShapePatchData q L T κ K.Λ (1/8) analyticBound K.Cg K.τStar K.Cy Ca (fun _=>N) strength μ n Φ G ∧
      CoarsePhasePatchData q L T κ K.Λ (1/8) analyticBound K.Cg K.τStar K.Cy K.Cpatch (fun _=>N) strength μ n Φ G := by
  obtain ⟨Cs,hCs,hSh⟩:=exists_common_shape_projection
  obtain ⟨Cp,hCp,hPh⟩:=exists_common_phase_projection
  obtain ⟨Ca,hCa,hGlobal⟩:=exists_global_shape_patch
  obtain ⟨_,_,hLower⟩:=BootstrapLowerGraphComparison.projections
  refine ⟨Cs,hCs,Cp,hCp,Ca,hCa,?_⟩
  intro q h3 C hC
  filter_upwards [eventually_scale_admissible h3,SourceEtaSmall.eventually_all_small h3 zero_lt_one,
    ConcentricMarginParameters.eventually_margin hC.1 1] with L hl hη hm
  intro H T κ N n hq h hκ K B r Φ G hg hK hu hδ hT hc hΦ hG
  let μ:=canonicalTags h
  have hU (mode:Fin 2):=on_unit h h3 mode
  have h1:=hT.2.trans hg.2.2.choose_spec.2.1.1.2
  have hn:=(hc.resolve_left (by decide)).1.le
  have he (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hRaw:=raw_from_donors (H:=fun _=>1) (fun _=>h1) h3 hl.1 hl.2 hC.1.le hC.2.1.le
    (by simpa only [mul_one] using hm) (fun _=>hn) (fun j=>(hη.2 j).2.2.le) strength he
    (fun mode=>(hU mode).1) μ (initial h) (fun mode j _ i=>((hU mode).2.2 j i).1)
    (fun mode j _ i=>(disk_properties h mode j i).1 1) (fun mode j _ i=>(disk_properties h mode j i).1 ⊤)
    (fun mode j _ i=>Eventually.of_forall (disk_properties h mode j i).2.1)
    (fun mode j _ i=>(disk_properties h mode j i).2.2.1)
    (fun mode t ht k hk i=>BootstrapChartMaterial.macro_carrier hg mode ⟨ht.1,ht.2.trans hT.2⟩ hk i)
    G hG.1.1.1
  have hActual:=(hLower hg hK.1 hl.1 hl.2 hu hδ hT hc hΦ hG).1
  have hy:=zero_le_one.trans hK.1
  have hFields:=coordinate_payment h3 hl.1 hl.2 hy (fun j=>(hη.2 j).2.2.le) strength μ Φ G hActual hRaw
  have rows:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ).1
  have hBoxes (t:ℝ) (ht:t∈Icc (0:ℝ) T) (mode:Fin 2) (j:Fin n):
      (actualParameters q L (μ mode) j (Φ j.castSucc mode) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ mode) j (Φ j.castSucc mode) t).2.2‖≤1/16:=
    ⟨(rows j.castSucc t ht mode).2.1,(rows j.castSucc t ht mode).2.2.1⟩
  have hCharts (t:ℝ) (ht:t∈Icc (0:ℝ) T) (mode:Fin 2) (j:Fin n):=(rows j.castSucc t ht mode).2.2.2
  obtain ⟨_,_,_,_,_,hPoint,hProjected,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPhasePatch⟩:=hG.1.1
  have hPatchAll (j:Fin n):=hGlobal (fun _=>N) strength μ (G j) (hPoint j) (hProjected j)
  obtain ⟨_,_,_,_,_,_,hPatch,_,_,_,hCg,_⟩:=hK
  have hM:0≤analyticBound:=by norm_num [analyticBound]
  refine ⟨hFields,?_,coarse_patch_payment hy hM (zero_le_one.trans hCg) hCa (fun _=>N) strength he μ Φ G
    hActual hPatchAll hBoxes hCharts,coarse_phase_patch_payment hy hM (zero_le_one.trans hCg)
    (zero_le_one.trans hPatch) (fun _=>N) strength he μ Φ G hActual hPoint hPhasePatch hBoxes hCharts⟩
  intro j t ht hClock
  dsimp only
  have hj:(j:ℕ)≤n:=j.isLt.le
  let jf:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  have heq:jf=j.castSucc:=Fin.ext rfl
  have hS:=hSh strength μ Φ G hFields hActual j hj t ht hClock
    (fun mode=>(hBoxes t ht mode j).1) (fun mode=>(hBoxes t ht mode j).2)
  have hP:=hPh strength μ Φ G hFields hActual j hj t ht hClock
    (fun mode=>(hBoxes t ht mode j).1) (fun mode=>(hBoxes t ht mode j).2)
  refine ⟨?_,?_,offset_projection_payment hy strength μ Φ G hActual hFields hBoxes j t ht hClock⟩
  · rw [←heq]
    simpa only [SourceShapeProjection.projected_smul,smul_sub] using hS.2.2.2.2.2 j.isLt
  · rw [←heq]
    simpa only [projected_smul,smul_sub] using hP.2.2.2.2.2 j.isLt

end EulerLean.Patch.BootstrapCoarserProjectionRows
