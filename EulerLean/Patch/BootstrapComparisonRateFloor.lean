import EulerLean.Patch.BootstrapNativeParameterJets
import EulerLean.Vortex.SourceStableRateDifference

/-! Both physical rates in (5.20)–(5.22) have the same positive lower
bound throughout the closed native chart. The stable coordinate uses
its quiet bound from the geometry at the current time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonRateFloor
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedLowerCoordinateC1 SourceSaddleRateDifference

theorem eventually_rates {q : ℝ} (h3 : 3≤q) (C : Constants) (hC : C.positive)
    (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) :
    ∀ᶠ L:ℝ in atTop, ∀ {H t : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
      {B : BootstrapRegimeComparison.Constants} {r : Reference},
      Regime C B r h H → t∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t →
      let p := fun mode=>ActualReceiverShapeBounds.state q L n (canonicalTags h mode) t
      lambda/2≤effectiveRate (p 1) (p 0) ∧ lambda/2≤SourceStableRateDifference.stableRate (p 1) (p 0) := by
  obtain ⟨K,hK,hcoef⟩ := SourceStableRateDifference.exists_bound
  have hK0 := zero_le_one.trans hK
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,_,_,_,href,_,_,_⟩ := hC
  have hε : (0:ℝ)<1/16 := by norm_num
  filter_upwards [ReferenceBox.eventually_all_small h3 (mul_nonneg hK0 href.le) hε,
    ReferenceBox.eventually_all_small h3 (mul_nonneg hK0 (mul_nonneg (by norm_num : (0:ℝ)≤2) hCV.le)) hε] with L hquiet hstable
  intro H t N n hq h B r hg ht hc
  let p := fun mode=>ActualReceiverShapeBounds.state q L n (canonicalTags h mode) t
  have geo := hg.2.2.choose_spec.2.1
  have hn := (hc.resolve_left (by decide)).1
  have htime : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans geo.1.2⟩
  have hb (mode : Fin 2) := ((geo.2.2 mode n hn.le t ht).2.2.2.2.1
    (BootstrapCoarserCharts.charts_on_prefix hc le_rfl le_rfl mode))
  have hbox (mode : Fin 2) : p mode∈smallSaddleBox := by
    apply OriginalReceiverStoppedCharts.state_mem
    rw [BootstrapChartMaterial.canonical_axes h hg.1 mode n htime]
    exact BootstrapChartMaterial.source_box_of_chart hU hδ (hb mode).1
  have hu : |(p 0).2.1|≤C.BRef*ReferenceBox.width q L n := by
    change |ContinuousUnstableObservable.value (axes q L n (canonicalTags h 0) t).1|≤_
    rw [BootstrapChartMaterial.canonical_axes h hg.1 0 n htime]
    exact (hb 0).2.2.2.2.1 rfl
  have hv : |(p 0).2.2|≤2*C.CV*ReferenceBox.width q L n := by
    change |CanonicalQuietStopMonitorsC1.stableValue (axes q L n (canonicalTags h 0) t).1|≤_
    rw [BootstrapChartMaterial.canonical_axes h hg.1 0 n htime]
    exact (hb 0).2.1
  have hbnd := hcoef (p 1) (hbox 1) (p 0) (hbox 0)
  exact ⟨hbnd.1.2.2.2 ((mul_le_mul_of_nonneg_left hu hK0).trans (by simpa only [mul_assoc] using (hquiet.2 n).le)),
    hbnd.2.2 ((mul_le_mul_of_nonneg_left hv hK0).trans (by simpa only [mul_assoc] using (hstable.2 n).le))⟩

end EulerLean.Patch.BootstrapComparisonRateFloor
