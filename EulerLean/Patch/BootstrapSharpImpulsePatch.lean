import EulerLean.Patch.BootstrapFinePatchResidual
import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1

/-! After cancellation of the internal signed forces, the normalized
impulse pays only the exterior Hessian times the two physical variances. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSharpImpulsePatch
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField TransportMoment CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison HierarchyQuietSelectedAlignedMeanC1 SourceNormalizationJetsC1
open CanonicalSpatialRescaling ClusterCorrectedTransport
open scoped ENNReal Topology

theorem eventually_on_chart {q:ℝ} (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (hC:C.positive) :
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
      {B:BootstrapRegimeComparison.Constants} {r:Reference},Regime C B r h H → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      SelectedSharpFinePatchData q L (C.cstar/32) T n N (fun mode=>(h.evolution mode).vorticity) (canonicalTags h) := by
  let rc:=C.cstar/32
  have hr:0<rc:=div_pos hC.2.2.2.2.1 (by norm_num)
  filter_upwards [BootstrapChartMaterial.eventually_chart_margins h3 (le_rfl:(0:ℝ)≤0) hC.1 hr.le] with L hl
  intro N n hq h H T B r hg hT hc t ht
  let μ:=canonicalTags h
  let Ω:=fun mode=>(h.evolution mode).vorticity
  let d:=Scales.d q L n
  let τ:=tau q L n
  let age:=t/τ
  let ν:=fun mode=>SourceNormalizationExteriorC1.components 0 τ d (μ mode n)
  let un:=fun mode=>velocity 0 τ d (fun z=>canonicalVelocity (Ω mode z))
  let Vi:=fun mode=>ClusterVarianceDynamics.exteriorField strength (ν mode) (un mode)
  let Vp:=fun mode=>ClusterVarianceDynamics.exteriorField (fun i=>Gamma q L n*strength i) (μ mode n)
    (fun z=>canonicalVelocity (Ω mode z))
  let Vr:=fun mode=>velocity 0 τ d (Vp mode)
  let er:=fun mode i=>deriv (centroid (ν mode i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν mode)) (Vr mode) age i
  let ei:=fun mode i=>deriv (centroid (ν mode i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν mode)) (Vi mode) age i
  have hn:=((hc.resolve_left (by decide)).1).le
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1.le,ht.2.le.trans hT.2⟩
  have hEnd:=hT.2.trans hg.2.2.choose_spec.2.1.1.2
  have htU:t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le.trans hEnd⟩
  have hτ:0<τ:=tau_pos q L n
  have hAge:age∈Ioo (0:ℝ) (T/τ):=⟨div_pos ht.1 hτ,div_lt_div_of_pos_right ht.2 hτ⟩
  have hTime:time 0 (tau q L n) age=t:=by simp only [time,age,τ,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hStop:0+τ*(T/τ)≤1:=by rw [zero_add,mul_div_cancel₀ _ hτ.ne'];exact hEnd
  have hU (mode:Fin 2):=on_unit h h3 mode
  have hCore (mode:Fin 2) (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers (μ mode n) i t) (d*rc)→μ mode n i t x=0:=by
    have he:=((hU mode).2.2 n i).2.2 t htU
    have hb:centers (μ mode n) i t=centers (tags h mode n) i t:=
      integral_congr_ae (he.mono fun x hx=>congrArg (fun z:ℝ=>z • x) hx)
    have hs:=BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le mode
    have hz:=vanishes_off h3 mode n i htU ((hg.2.2.choose_spec.2.1.2.2 mode n hn t htH).2.2.2.1 (Or.inl hs) i)
    rw [hb,mul_comm d rc]
    filter_upwards [hz] with x hx ho
    exact hx (fun hi=>ho (Metric.ball_subset_closedBall hi))
  have hRaw:=HierarchyNormalizedOffsetErrorSharpPairAt.bound_at (tin:=0) (s:=age) h3 hl.1 (fun _=>1)
    (fun _=>C.δloc) (fun _=>rc) (fun _=>T/τ) (fun _=>N) n (fun _=>zero_lt_one) (fun _=>hC.1)
    (fun _=>hC.2.1.le) (fun _=>hr) (fun _=>hn) (fun _=>hl.2.2.2 n)
    (fun _=>div_nonneg hT.1 hτ.le) le_rfl (fun _=>hStop) (fun _=>hAge) Ω _ _ _ (fun mode=>(hU mode).1)
    (fun mode=>(hU mode).2.1) (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) 1)
    (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) ⊤) μ (initial h)
    (fun mode k _ i=>((hU mode).2.2 k i).1) (fun mode=>Eventually.of_forall (congrFun (initial_partition h mode)))
    (fun mode k _ i=>(disk_properties h mode k i).1 1) (fun mode k _ i=>(disk_properties h mode k i).1 ⊤)
    (fun mode k _ i=>Eventually.of_forall (disk_properties h mode k i).2.1)
    (fun mode k _ i=>(disk_properties h mode k i).2.2.1) (fun mode i=>(disk_properties h mode n i).2.2.2)
    (fun mode i=>((hU mode).2.2 n i).2.1) (fun mode=>reference h mode t)
    (fun mode k hk i=>by simpa only [hTime] using BootstrapChartMaterial.macro_carrier hg mode htH hk i)
    (fun mode i=>by simpa only [hTime] using hCore mode i)
  have hField (mode:Fin 2):Vi mode age=Vr mode age:=funext (hRaw.1 mode).1.1
  have he (mode:Fin 2):ei mode=er mode:=by
    funext i
    dsimp only [ei,er,PrescribedExteriorTransport.sourcePointVelocity]
    rw [hField mode]
  change ‖(positionRatio q L n)⁻¹ • SourceOffsetProjection.Loff (ei 1-ei 0)‖≤_
  rw [he 1,he 0]
  simpa only [hTime,er,ν,Vr,Vp,d,τ] using hRaw.2.2.2

end EulerLean.Patch.BootstrapSharpImpulsePatch
