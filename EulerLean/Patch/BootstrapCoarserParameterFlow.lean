import EulerLean.Patch.BootstrapCoarserCharts
import EulerLean.Patch.HierarchySourceFullParameterJetC1

/-! The original flows provide the full chart differential on the
receiver and every larger configuration through the current endpoint. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserParameterFlow
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal

theorem parameters_eq {q L t : ℝ} {N : ℕ} {hq : 1<q} (h : Pair q L N hq)
    (h3 : 3≤q) (ht : t∈Icc (0:ℝ) 1) (mode : Fin 2) (j : ℕ) (φ : ℝ→ℝ) :
    actualParameters q L (canonicalTags h mode) j φ t = actualParameters q L (tags h mode) j φ t := by
  let params := fun γ : FullChartSmooth.AxesOffset =>
    ((Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2),(φ t,γ.2))
  exact congrArg params (BootstrapChartMaterial.canonical_axes h h3 mode j ht)

theorem full_on_prefix :
    ∃ Cres>0, ∃ Cphase>0, ∀ {q L H T : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
      {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference},
      Regime C B r h H → Real.log 8≤L → Real.log 2≤3*alpha q*L →
      2*C.hStar≤1/16 → C.δstar≤1/16 → 0<T → T≤H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      ∀ j : Fin (n+1), ∀ mode : Fin 2,
        HierarchySourceFullParameterJetC1.FullParameterJetData q L C.δloc 0 (T/tau q L j)
          Cphase Cres j N (h.evolution mode).vorticity (canonicalTags h mode) := by
  obtain ⟨Cres,hres,Cphase,hphase,hjets⟩ := HierarchySourceFullParameterJetC1.exists_bound
  refine ⟨Cres,hres,Cphase,hphase,?_⟩
  intro q L H T N n hq h C B r hg hL hscale hU hδ hT hTH hc j mode
  have geo := hg.2.2.choose_spec.2.1
  have hT1 := hTH.trans geo.1.2
  have hτ := tau_pos q L j
  have hj : (j:ℕ)≤n := Nat.le_of_lt_succ j.isLt
  have hjN : (j:ℕ)≤N := hj.trans ((hc.resolve_left (by decide)).1.le)
  have hEnd : 0+tau q L j*(T/tau q L j)=T := by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hf := on_unit h hg.1 mode
  have hd := disk_properties h mode
  have hp := hjets zero_lt_one hg.1 hL hscale hg.2.1.1.1 hg.2.1.1.2.1.le
    hjN (div_nonneg hT.le hτ.le) (le_rfl:(0:ℝ)≤0) (hEnd.le.trans hT1)
    hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (canonicalTags h mode) (initial h mode) (fun k _ i=>(hf.2.2 k i).1)
    (Eventually.of_forall (congrFun (initial_partition h mode)))
    (fun k _ i=>(hd k i).1 1) (fun k _ i=>(hd k i).1 ⊤) (fun k _ i=>Eventually.of_forall (hd k i).2.1)
    (fun k _ i=>(hd k i).2.2.1) (fun k _ i=>(hd k i).2.2.2) (fun k _ i=>(hf.2.2 k i).2.1)
  apply hp.2 (hT.trans_eq hEnd.symm)
  intro t ht
  rw [hEnd] at ht
  change axes q L j (canonicalTags h mode) t∈SourceQuietChartClosure.sourceBox
  rw [BootstrapChartMaterial.canonical_axes h hg.1 mode j ⟨ht.1,ht.2.trans hT1⟩]
  apply BootstrapChartMaterial.source_box_of_chart hU hδ
  exact ((geo.2.2 mode j hjN t ⟨ht.1,ht.2.trans hTH⟩).2.2.2.2.1
    (BootstrapCoarserCharts.charts_on_prefix hc hj ht.2 mode)).1

end EulerLean.Patch.BootstrapCoarserParameterFlow
