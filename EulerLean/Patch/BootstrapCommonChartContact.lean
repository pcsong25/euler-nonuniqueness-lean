import EulerLean.Patch.BootstrapChartInteriorContact
import EulerLean.Patch.BootstrapRotationOnChartContact
import EulerLean.Patch.BootstrapStageNeighborhood

/-! Openness of the saddle coordinate domain and of the integrated
rotation guard at the same physical chart contact. The original section
at the end determines the chart on every shorter prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCommonChartContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry
open Definition41 BootstrapSectionTimes BootstrapChartAllowanceUniform BootstrapStageNeighborhood
open private chart_past from EulerLean.Patch.BootstrapChartMaterial
open scoped Topology

theorem eventually_from_prefixes {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hd:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H Ccap ψ:ℝ} {v:VortexState},
      H∈Ioo (0:ℝ) 1 → Prepared h C.BRef v ψ →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap) →
      ∀(mode:Fin 2),n≤N → inStage q L N n H C.hStar C.Rout (tags h) mode .chart H →
      ∃U∈Ioc H (1:ℝ),∀t∈Icc H U,InChart C h mode n t ∧
        IntervalIntegrable (rotationDefect h mode n) volume 0 (t/tau q L n) ∧
        (∫s in 0..t/tau q L n,rotationDefect h mode n s)<2*C.CW:=by
  filter_upwards [BootstrapStrictChartCoordinates.eventually_on_chart h3 hr B hB hu hd] with L coords
  intro N n hq h H Ccap ψ v hH hp before mode hn chart
  have old (t:ℝ) (ht:t∈Ico (0:ℝ) H):inStage q L N n t C.hStar C.Rout (tags h) mode .chart t:=
    (BootstrapSectionRestriction.inStage_prefix h h3 ht.1 ⟨hH.1.le,hH.2.le⟩ ht.2.le mode .chart le_rfl).mpr
      (chart_past ht.2.le chart)
  have near:=BootstrapChartInteriorContact.from_left h3 hr.1 hu hd mode n ⟨hH.1,hH.2.le⟩ (fun t ht=>by
    have reg:=(before t ht).1
    have ch:=old t ht
    exact ⟨((reg.2.2.choose_spec.2.1.2.2 mode n hn t ⟨ht.1,le_rfl⟩).2.2.2.2.1 ch).1,
      coords reg hp hn ⟨ht.1,le_rfl⟩ mode ch⟩)
  obtain ⟨V,hV,dom⟩:=right_interval hH.1.le hH.2 near
  obtain ⟨W,hW,rot⟩:=BootstrapRotationOnChartContact.from_prefixes hH.1 hH.2 hd ha hk mode hn
    (fun t ht=>⟨(before t ht).1,(before t ht).2,old t ht⟩)
  exact ⟨min V W,⟨lt_min hV.1 hW.1,(min_le_left ..).trans hV.2⟩,fun t ht=>
    ⟨dom t ⟨ht.1,ht.2.trans (min_le_left ..)⟩,rot t ⟨ht.1,ht.2.trans (min_le_right ..)⟩⟩⟩

end EulerLean.Patch.BootstrapCommonChartContact
