import EulerLean.Patch.BootstrapCoarserGraphIdentification
import Batteries.Tactic.OpenPrivate

/-! The lower-field projection bounds for the physical phases retained by
the bootstrap. The same graph controls the shape and the lifted phase. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapLowerGraphComparison
open Set MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerShapeC1
open private actual_coordinates actual_shape from EulerLean.Patch.OriginalFamilyLowerGraph

theorem projections :
    ∃Cs>0,∀{q L H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
      {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
      {K:Parameters} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → 1≤K.Cy → Real.log 8≤L → Real.log 2≤3*alpha q*L →
      2*C.hStar≤1/16 → C.δstar≤1/16 → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      ActualCoordinateData q L T κ K.Λ K.τStar K.Cy K.Cphase
        (HierarchyMatchedLowerCoordinatePhaseC1.comparisonConstant K.Cy K.Cphase) (canonicalTags h) n Φ G ∧
      ActualLowerShapeData q L T κ K.Λ K.τStar K.Cy Cs (canonicalTags h) n Φ G := by
  obtain ⟨Cs,hCs,hbound⟩:=SourceShapeProjection.exists_bound
  refine ⟨Cs,hCs,?_⟩
  intro q L H T κ N n hq h hκ C B r K Φ G hg hy hl hscale hu hδ hT hc hΦ hG
  have hrows:=(BootstrapNativeParameterJets.on_chart hg hl hscale hu hδ hT hc hΦ).1
  have hPar (t:ℝ) (ht:t∈Icc (0:ℝ) T) (mode:Fin 2) (j:Fin (n+1)):=(hrows j t ht mode).2
  have hcoord:=actual_coordinates hG hPar
  exact ⟨hcoord,actual_shape hCs hy hbound hG hcoord (fun t ht mode j=>⟨(hPar t ht mode j).1,(hPar t ht mode j).2.1⟩)⟩

end EulerLean.Patch.BootstrapLowerGraphComparison
