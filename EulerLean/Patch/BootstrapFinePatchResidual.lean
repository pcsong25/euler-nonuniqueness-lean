import EulerLean.Patch.BootstrapNativeParameterJets
import EulerLean.Patch.OriginalFamilyFinePatchSize
import Batteries.Tactic.OpenPrivate

/-! Physical centroid averaging errors on both native chart histories.
The Hessian, variances and radius all refer to the actual rescaled disks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFinePatchResidual
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open CanonicalSpatialRescaling SelectedFineTriangularWeightedRemainderHelper
open scoped ENNReal Topology
open private one_history from EulerLean.Patch.OriginalFamilyFinePatchSize

theorem eventually_all {q : ℝ} (h3 : 3≤q) (C : BootstrapRegimeGeometry.Constants)
    (hC : C.positive) (hcstar : C.cstar≤1) (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) :
    let r₀ := C.cstar/16
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq : 1<q} {h : Pair q L N hq} {H t:ℝ}
      {B : BootstrapRegimeComparison.Constants} {r : Reference},Regime C B r h H →
      t∈Ioo (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t →
      let μ := canonicalTags h
      let Ω := fun mode=>(h.evolution mode).vorticity
      ActualFinePatchSizeData q L (2*r₀) t n Ω μ ∧
        ∀ mode:Fin 2,(∑i, variance (μ mode n i t))≤8*C.Crot*(a q L n)^2 := by
  let r₀:=C.cstar/16
  have hr : 0<r₀ := div_pos hC.2.2.2.2.1 (by norm_num)
  have hrmax : r₀≤1/16 := div_le_div_of_nonneg_right hcstar (by norm_num)
  filter_upwards [BootstrapChartMaterial.eventually_chart_margins (r:=2*r₀) h3 (le_rfl:(0:ℝ)≤0) hC.1
    (mul_nonneg (by norm_num) hr.le)] with L hl
  intro N n hq h H t B r hg ht hchart
  let μ:=canonicalTags h
  let Ω:=fun mode=>(h.evolution mode).vorticity
  have hn:=(hchart.resolve_left (by decide)).1.le
  have htH:=Ioo_subset_Icc_self ht
  have ht1:Ioo (0:ℝ) H ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl hg.2.2.choose_spec.2.1.1.2
  have hAt (mode:Fin 2) := BootstrapCoarserCharts.charts_on_prefix hchart (le_rfl:n≤n) le_rfl mode
  have hCore (mode:Fin 2) (i:Fin 4) : ∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ mode n i) t) (d q L n*(r₀/2))→μ mode n i t x=0 := by
    have hf:=on_unit h h3 mode
    have he:=((hf.2.2 n i).2.2 t (Ioo_subset_Icc_self (ht1 ht)))
    have hb : centroid (μ mode n i) t=centroid (tags h mode n i) t :=
      integral_congr_ae (he.mono fun x hx=>congrArg (fun v:ℝ=>v • x) hx)
    have hloc:=(hg.2.2.choose_spec.2.1.2.2 mode n hn t htH).2.2.2.1 (Or.inl (hAt mode)) i
    have hzero:=vanishes_off h3 mode n i (Ioo_subset_Icc_self (ht1 ht)) hloc
    have hradius : (C.cstar/32)*d q L n=d q L n*(r₀/2) := by dsimp only [r₀];ring
    rw [hb]
    filter_upwards [hzero] with x hz
    intro ho
    apply hz
    rw [hradius]
    exact fun hi=>ho (Metric.ball_subset_closedBall hi)
  have hOne (mode:Fin 2) := by
    have hf:=on_unit h h3 mode
    have hd:=disk_properties h mode
    have hBox:=BootstrapChartMaterial.source_box_of_chart hU hδ
      (((hg.2.2.choose_spec.2.1.2.2 mode n hn t htH).2.2.2.2.1 (hAt mode)).1)
    rw [←BootstrapChartMaterial.canonical_axes h h3 mode n (Ioo_subset_Icc_self (ht1 ht))] at hBox
    exact one_history h3 hl.1 hC.1 hC.2.1.le hr hrmax hn (hl.2.2.2 n)
      hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
      (μ mode) (initial h mode) (fun k _ i=>(hf.2.2 k i).1)
      (Eventually.of_forall (congrFun (initial_partition h mode))) (fun k _ i=>(hd k i).1 1)
      (fun k _ i=>(hd k i).1 ⊤) (fun k _ i=>Eventually.of_forall (hd k i).2.1)
      (fun k _ i=>(hd k i).2.2.1) (fun k _ i=>(hd k i).2.2.2) (fun k _ i=>(hf.2.2 k i).2.1)
      (ht1 ht) (reference h mode t) (fun k hk i=>BootstrapChartMaterial.macro_carrier hg mode htH hk i)
      hBox (hCore mode)
  have hvariance:=HierarchyVarianceFactorScaling.variance_factor_dilation q L n (fun mode i=>μ mode n i t)
    (fun mode i=>((hOne mode).1 i).1) (fun mode i=>((hOne mode).1 i).2)
  refine ⟨⟨fun mode=>(hOne mode).2,?_⟩,fun mode=>?_⟩
  · simpa only [SourceNormalizationExteriorC1.components,time,zero_add,
      mul_div_cancel₀ _ (tau_pos q L n).ne'] using hvariance.2
  · simpa only [show 4*(2*C.Crot)=8*C.Crot by ring] using
      BootstrapChartMaterial.chart_variance hg mode hn htH (hAt mode)

end EulerLean.Patch.BootstrapFinePatchResidual
