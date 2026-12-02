import EulerLean.Patch.BootstrapDormantUnstableMargin
import EulerLean.Patch.BootstrapPositiveSection

/-! Strict coordinate margins for the compact saddle chart on the genuine
stopped interval, including a receiver whose adjacent donor has not arrived. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStrictChartCoordinates
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes
open BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison BootstrapPositiveSection
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1 SelectedTriggeredLevelErrorSmallHelper
variable {q L:ℝ} {N:ℕ} {hq:1<q}

def Bounds (C:BootstrapRegimeGeometry.Constants) (h:Pair q L N hq) (mode:Fin 2) (n:ℕ) (t:ℝ):Prop:=
  |unstable q L n (tags h mode) t|≤3*C.hStar/2 ∧ |stable q L n (tags h mode) t|≤C.δstar/2 ∧
    |action q L n (tags h mode) t-1|≤C.δstar/2 ∧ ‖offset q L n (tags h mode) t‖≤C.δstar/2

private theorem estimates {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants}
    {r:Reference} {h:Pair q L N hq} {H t:ℝ} (reg:Regime C B r h H) (mode:Fin 2) {n:ℕ} (hn:n≤N)
    (ht:t∈Icc (0:ℝ) H) (chart:inStage q L N n H C.hStar C.Rout (tags h) mode .chart t):
    let E:=error q L C n t
    |stable q L n (tags h mode) t|≤E ∧ |action q L n (tags h mode) t-1|≤E ∧
      ‖offset q L n (tags h mode) t‖≤E ∧ |unstable q L n (tags h 0) t|≤E:=by
  have hg:=reg.2.2.choose_spec.2.1
  obtain ⟨_,hV,hA,hχ,_⟩:=(hg.2.2 mode n hn t ht).2.2.2.2.1 chart
  have hQ:=((hg.2.2 0 n hn t ht).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,hCA,hCχ,_,hB,_⟩:=reg.2.1.1
  simp only [error,stateError,abs_of_pos hB,abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hCV),
    abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hCA),abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hCχ)]
  exact ⟨hV.trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))),
    hA.trans (le_max_left ..),hχ.trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))),
    hQ.trans ((le_max_left ..).trans (le_max_right ..))⟩

theorem eventually_on_chart {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H t ψ:ℝ} {v:VortexState},
      Regime C B r h H → Prepared h C.BRef v ψ → n≤N → t∈Icc (0:ℝ) H → ∀mode:Fin 2,
      inStage q L N n H C.hStar C.Rout (tags h) mode .chart t → Bounds C h mode n t:=by
  have hh:=hr.1.2.2.1
  have hδ:=hr.1.2.2.2.1
  filter_upwards [BootstrapDormantUnstableMargin.eventually_small h3 hr B hB hu hd hh,
    eventually_error h3 C 0 (lt_min (half_pos hh) (half_pos hδ))] with L dormant small
  intro N n hq h H t ψ v reg hp hn ht mode chart
  obtain ⟨hv,ha,hx,hqU⟩:=estimates reg mode hn ht chart
  have he:=(small n t ⟨ht.1,ht.2.trans reg.2.2.choose_spec.2.1.1.2⟩).2.1.le
  have hbox:=he.trans (min_le_right ..)
  have quiet:=hqU.trans (he.trans (min_le_left ..))
  refine ⟨?_,hv.trans hbox,ha.trans hbox,hx.trans hbox⟩
  fin_cases mode
  · change |unstable q L n (tags h 0) t|≤3*C.hStar/2
    linarith only [quiet,hh]
  · change |unstable q L n (tags h 1) t|≤3*C.hStar/2
    have hn':n<N:=(chart.resolve_left (by decide)).1
    by_cases before:∀te,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → t≤te
    · have hD:=dormant reg hp hn' ht before
      linarith only [hD,hh]
    · push Not at before
      obtain ⟨te,hit,hAfter⟩:=before
      obtain ⟨Φ,G,history⟩:=reg.2.2.choose_spec.2.2.2 n hn'
      have row:=history te t ht ⟨hn',hit,hAfter.le,chart⟩
      let s:=(t-te)/tau q L n
      have clock:time te (tau q L n) s=t:=by dsimp only [s,time];rw [mul_div_cancel₀ _ (tau_pos q L n).ne'];ring
      have boxes (m:Fin 2):axes q L n (tags h m) (time te (tau q L n) s)∈SourceQuietChartClosure.sourceBox:=by
        rw [clock]
        apply BootstrapChartMaterial.source_box_of_chart hu hd
        apply ((reg.2.2.choose_spec.2.1.2.2 m n hn t ht).2.2.2.2.1 _).1
        fin_cases m
        · exact Or.inl rfl
        · exact chart
      have diff:=MaterialCombinedGeometricStop.actualDifference_trace Φ boxes
      rw [clock] at diff
      have hdif:|MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t|≤C.hStar:=
        diff.symm ▸ row.2.2.2.2.2.1
      change |unstable q L n (tags h 1) t-unstable q L n (tags h 0) t|≤C.hStar at hdif
      have tri:=abs_add_le (unstable q L n (tags h 1) t-unstable q L n (tags h 0) t) (unstable q L n (tags h 0) t)
      rw [sub_add_cancel] at tri
      linarith only [tri,hdif,quiet]

end EulerLean.Patch.BootstrapStrictChartCoordinates
