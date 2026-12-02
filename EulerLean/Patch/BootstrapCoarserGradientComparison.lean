import EulerLean.Patch.BootstrapLowerGraphComparison
import EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

/-! Control the translated full gradient at every coarser observer with
the actual physical chart and graph maximum from (5.10). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserGradientComparison
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyMatchedLowerNeutralTailCouplingC1
open private exists_paid_full_gradient from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1

theorem eventually_on_prefix :
    ∃Cf≥(1:ℝ),∀{q:ℝ},3≤q→∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {hκ:0<κ} {K:Parameters} {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {Φ:Phases n} {G:Graphs n}, Regime C B r h H → K.valid κ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
      PaidFullGradientCoordinateData q L T κ K.Λ K.τStar K.Cy Cf (fun _=>N) (canonicalTags h) n Φ G := by
  obtain ⟨Cf,hCf,hpay⟩:=exists_paid_full_gradient
  obtain ⟨_,_,hLower⟩:=BootstrapLowerGraphComparison.projections
  refine ⟨Cf,hCf,?_⟩
  intro q h3
  filter_upwards [eventually_scale_admissible h3,SourceEtaSmall.eventually_all_small h3 zero_lt_one] with L hl hη
  intro H T κ N n hq h hκ K C B r Φ G hg hK hu hδ hT hc hΦ hG
  have hcoords:=(hLower hg hK.1 hl.1 hl.2 hu hδ hT hc hΦ hG).1
  have hrows:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ).1 (Fin.last n)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTail,_⟩:=hG.1.1
  exact hpay q L T κ K.Λ K.τStar K.Cy K.Cphase _ n _ _ Φ G h3 hl.1 hl.2 (zero_le_one.trans hK.1)
    (fun j=>(hη.2 j).2.2.le) hcoords hTail hrows

end EulerLean.Patch.BootstrapCoarserGradientComparison
