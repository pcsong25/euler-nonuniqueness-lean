import EulerLean.Patch.BootstrapMeasuredOutgoingSection
import EulerLean.Patch.OriginalReceiverPhaseCorrection
import EulerLean.Patch.BootstrapPositiveStart

/-! The corrected mean phase from physical time zero to a native chart
endpoint. Its history uses the actual transported disks and a real phase
anchored to the original axes. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPrimitiveChartHistory
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

def axesPath {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (mode:Fin 2) (n:ℕ) (s:ℝ) :
    FullChartSmooth.AxesOffset := axes q L n (canonicalTags h mode) (time 0 (tau q L n) s)

def unstablePath {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (mode:Fin 2) (n:ℕ) (s:ℝ) : ℝ :=
  let γ:=axesPath h mode n s
  ActualSaddle.U γ.1.1 γ.1.2

def price {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (mode:Fin 2) (C:Constants) (n:ℕ) (s:ℝ) : ℝ :=
  let γ:=axesPath h mode n s
  |Intrinsic.A γ.1.1 γ.1.2-1|+|ActualSaddle.V γ.1.1 γ.1.2|+‖γ.2‖^2+
    tau q L n*Scales.h L^beta q+(4*(2*C.Crot)*(8192+256))*(eta q L n)^2

def Data {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (mode:Fin 2) (C:Constants)
    (n:ℕ) (T A:ℝ) (θ:ℝ→ℝ) : Prop :=
  let S:=T/tau q L n
  let γ:=axesPath h mode n
  let U:=unstablePath h mode n
  let R:=fun s=>θ s+s-PhasePrimitive.P (U s)
  let cost:=price h mode C n
  AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc (0:ℝ) S) ∧
    θ 0=Complex.arg (γ 0).1.1-SourceCommonPhasePaths.relativePhase (γ 0).1/2 ∧
    (∀s∈Icc (0:ℝ) S,γ s=FullChartSmooth.inverseTuple
      ((Intrinsic.A (γ s).1.1 (γ s).1.2,U s,ActualSaddle.V (γ s).1.1 (γ s).1.2),(θ s,(γ s).2))) ∧
    AbsolutelyContinuousOnInterval U 0 S ∧ AbsolutelyContinuousOnInterval R 0 S ∧
    IntervalIntegrable (fun s=>|deriv R s|) volume 0 S ∧ IntervalIntegrable cost volume 0 S ∧
    (∀s∈Ioo (0:ℝ) S,|deriv R s|≤A*cost s) ∧ ∀s∈Icc (0:ℝ) S,
      (∫v in 0..s,|deriv R v|)≤A*(∫v in 0..s,cost v) ∧
      |R s-R 0|≤A*(∫v in 0..s,cost v)

private theorem chart_gap_le_one {C:Constants} {r:Reference} (hr:r.valid C) : C.cstar≤1 := by
  let p:FullChartSmooth.Parameters:=((1,0,0),(0,0))
  have hp:chartParameters C p:=by
    obtain ⟨_,_,hh,hδ,_⟩:=hr.1
    dsimp only [chartParameters,p]
    simp only [abs_zero,sub_self,norm_zero]
    exact ⟨by positivity,hδ.le,hδ.le,hδ.le⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hchart,_⟩:=hr
  have hsep:=(hchart p hp).2.2.1 0 1 (by decide)
  have hgeom:=CenteredGeometry.source_box_geometry (1:ℝ) 0 0 0 (0:Plane)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hhi:‖FullChartSmooth.inverseConfiguration p 0-FullChartSmooth.inverseConfiguration p 1‖≤2+2:=
    (norm_sub_le _ _).trans (add_le_add (hgeom.2.1 0) (hgeom.2.1 1))
  linarith only [hsep,hhi]

theorem on_chart {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) :
    ∃A>(0:ℝ),∀ᶠ L:ℝ in atTop,∀{H T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants},Regime C B r h H → 0<T → T≤H → n≤N → ∀mode:Fin 2,
      (∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) →
      ∃θ,Data h mode C n T A θ := by
  obtain ⟨A,hA,hkernel⟩:=OriginalReceiverPhaseCorrection.exists_canonical_history
  let rad:=C.cstar/32
  have hrad:0<rad:=div_pos hr.1.2.2.2.2.1 (by norm_num)
  have hrad1:rad≤1/16:=by dsimp only [rad];linarith only [chart_gap_le_one hr]
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_scale_admissible h3,ConcentricMarginParameters.eventually_margin
    (half_pos hr.1.1) (8*rad)] with L hl hmargin
  intro H T N n hq h B hg hT hTH hn mode hChart
  have hT1:=hTH.trans hg.2.2.choose_spec.2.1.1.2
  have hf:=on_unit h h3 mode
  have hΩ₁:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hΩtop:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hloc:=hr.1.1
  have hM:=NormalizedSourceReceiverGeometry.physical_radius_margin h3 (L_pos_of_log_eight_le hl.1).le
    hrad.le hloc hmargin n
  have hZ:=(TransportedCanonicalReference.bounds (q:=q)
    (M:=(eLpNorm _ 1 volume).toReal+(eLpNorm _ (ENNReal.ofReal q) volume).toReal)
    zero_lt_one (by linarith only [h3]) hf.1 hf.2.1 hΩ₁ hΩtop le_rfl).1
  have hrot:0<C.Crot:=hr.1.2.2.2.2.2.2.2.2.1
  have htag:=disk_properties h mode
  have htime (s:ℝ) (hs:s∈Icc (0:ℝ) (T/tau q L n)):time 0 (tau q L n) s∈Icc (0:ℝ) T:=by
    simp only [time,zero_add]
    exact ⟨mul_nonneg (tau_pos q L n).le hs.1,by simpa only [mul_comm] using (le_div_iff₀ (tau_pos q L n)).mp hs.2⟩
  have hh:=hkernel hT hT1 h3 hl.1 hl.2 hloc hr.1.2.1.le (by positivity : 0≤2*C.Crot)
    hrad hrad1 hn hM (hf.1.restrict hT.le hT1) (hf.2.1.restrict hT1) hΩ₁ hΩtop
    (canonicalTags h mode) (initial h mode) (fun k _ i=>(hf.2.2 k i).1.restrict hT1)
    (Eventually.of_forall (congrFun (initial_partition h mode)))
    (fun k _ i=>(htag k i).1 1) (fun k _ i=>(htag k i).1 ⊤) (fun k _ i=>Eventually.of_forall (htag k i).2.1)
    (fun k _ i=>(htag k i).2.2.1) (fun k _ i=>(htag k i).2.2.2)
    (fun k _ i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hf.2.2 k i).2.1 hT1)
    (reference h mode) hZ.continuous.continuousOn
    (fun t ht k hk=>BootstrapChartMaterial.macro_carrier hg mode ⟨ht.1,ht.2.trans hTH⟩ hk)
    (fun t ht=>BootstrapArcMaterial.macro_centroid hg mode ⟨ht.1,ht.2.trans hTH⟩ hn)
    (fun t ht=>BootstrapChartMaterial.chart_variance hg mode hn ⟨ht.1,ht.2.trans hTH⟩ (hChart t ht))
    (fun s hs i=>BootstrapChartMaterial.normalized_chart_carrier hg mode hn
      ⟨(htime s hs).1,(htime s hs).2.trans hTH⟩ (hChart _ (htime s hs)) i)
  apply hh
  intro s hs
  let t:=time 0 (tau q L n) s
  change axes q L n (canonicalTags h mode) t∈SourceQuietChartClosure.sourceBox
  have ht:=htime s hs
  rw [BootstrapChartMaterial.canonical_axes h h3 mode n ⟨ht.1,ht.2.trans hT1⟩]
  exact BootstrapChartMaterial.source_box_of_chart hU hδ ((hg.2.2.choose_spec.2.1.2.2 mode n hn t
    ⟨ht.1,ht.2.trans hTH⟩).2.2.2.2.1 (hChart t ht)).1

end EulerLean.Patch.BootstrapPrimitiveChartHistory
