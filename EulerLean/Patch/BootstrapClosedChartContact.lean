import EulerLean.Patch.BootstrapCommonChartContact

/-! The original chart and measured rotation cost at a positive closed
endpoint, including physical time one where no right extension is available. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapClosedChartContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapSectionTimes BootstrapChartAllowanceUniform BootstrapStageNeighborhood HierarchySourceCurrentWeightedDefectC1
open private old_geometry from EulerLean.Patch.BootstrapRotationOnChartContact
open private action_continuous primitive from EulerLean.Patch.BootstrapPhysicalRotationGuard
open private chart_past from EulerLean.Patch.BootstrapChartMaterial
open scoped Topology

theorem eventually_at_end {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hd:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H Ccap ψ:ℝ} {v:VortexState},
      H∈Ioc (0:ℝ) 1 → Prepared h C.BRef v ψ →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap) → ∀mode:Fin 2,n≤N →
      inStage q L N n H C.hStar C.Rout (tags h) mode .chart H →
      InChart C h mode n H ∧ IntervalIntegrable (rotationDefect h mode n) volume 0 (H/tau q L n) ∧
        (∫s in 0..H/tau q L n,rotationDefect h mode n s)≤C.CW:=by
  filter_upwards [BootstrapStrictChartCoordinates.eventually_on_chart h3 hr B hB hu hd] with L coords
  intro N n hq h H Ccap ψ v hH hp before mode hn chart
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have sub:Ico (0:ℝ) H⊆Icc (0:ℝ) 1:=fun t ht=>⟨ht.1,ht.2.le.trans hH.2⟩
  have cl:H∈closure (Ico (0:ℝ) H):=by rw [closure_Ico hH.1.ne];exact ⟨hH.1.le,le_rfl⟩
  have old (t:ℝ) (ht:t∈Ico (0:ℝ) H):inStage q L N n t C.hStar C.Rout (tags h) mode .chart t:=
    (BootstrapSectionRestriction.inStage_prefix h h3 ht.1 unit ht.2.le mode .chart le_rfl).mpr (chart_past ht.2.le chart)
  have near:=BootstrapChartInteriorContact.from_left h3 hr.1 hu hd mode n hH (fun t ht=>by
    have reg:=(before t ht).1
    exact ⟨((reg.2.2.choose_spec.2.1.2.2 mode n hn t ⟨ht.1,le_rfl⟩).2.2.2.2.1 (old t ht)).1,
      coords reg hp hn ⟨ht.1,le_rfl⟩ mode (old t ht)⟩)
  have floor (t:ℝ) (ht:t∈Ico (0:ℝ) H):=old_geometry (before t ht).1 hd ha hk mode hn ⟨ht.1,le_rfl⟩ (old t ht)
  have closed (f:ℝ→ℝ) (c:ℝ) (cont:ContinuousOn f (Icc (0:ℝ) 1)) (b:∀t∈Ico (0:ℝ) H,c≤f t):
      ∀t∈Icc (0:ℝ) H,c≤f t:=by
    intro t ht
    rcases ht.2.lt_or_eq with lt | rfl
    · exact b t ⟨ht.1,lt⟩
    · exact ContinuousWithinAt.closure_le cl continuousWithinAt_const ((cont t unit).mono sub) b
  have takeA:=closed _ (3/4) (action_continuous h h3 mode n) (fun t ht=>(floor t ht).1)
  have hi:=BootstrapPhysicalRotationIntegral.integrable h h3 mode n hH.1 hH.2
    (mul_pos hr.1.2.2.2.2.1 (d_pos q L n)) (fun t ht=>(by norm_num:(1/2:ℝ)≤3/4).trans (takeA t ht))
    (fun t ht i j hij=>closed _ _ (((center_continuous h h3 mode n i).sub (center_continuous h h3 mode n j)).norm)
      (fun s hs=>(floor s hs).2 i j hij) t ht)
  have pc:=primitive h mode n hH.1.le hi
  refine ⟨mem_of_mem_nhdsWithin (t:={t|InChart C h mode n t}) unit near,hi,ContinuousWithinAt.closure_le cl
    ((pc H ⟨hH.1.le,le_rfl⟩).mono Ico_subset_Icc_self) continuousWithinAt_const ?_⟩
  intro t ht
  exact ((before t ht).2.1 ⟨ht.1,le_rfl⟩ hn mode (old t ht)).2.2 _ ⟨div_nonneg ht.1 (tau_pos q L n).le,le_rfl⟩

end EulerLean.Patch.BootstrapClosedChartContact
