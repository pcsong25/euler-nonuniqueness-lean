import EulerLean.Patch.BootstrapSectionChartOrigin
import EulerLean.Patch.BootstrapPrimitiveChartHistory
import EulerLean.Patch.OriginalReceiverDelayEndpoint

/-! The physical shape jet used in the delay integral of Lemma 5.9.
It comes from the original transported disks, the signed source jet and
its actual variance, core and remote bounds on the same closed chart. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionDelayResidual
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open private chart_gap_le_one from EulerLean.Patch.BootstrapPrimitiveChartHistory
open scoped ENNReal Topology

def shape {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (mode:Fin 2) (n:ℕ) (s:ℝ) :
    SourceSaddleRateDifference.Shape :=
  ActualReceiverShapeBounds.state q L n (canonicalTags h mode) (time 0 (tau q L n) s)

theorem on_chart_of_origin {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) :
    ∀ᶠ L:ℝ in atTop,∀{H T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants},Regime C B r h H → BootstrapSectionChartOrigin.AtOrigin h n →
      0<T → T≤H → n<N → ∀mode:Fin 2,
      (∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) →
      let p:=shape h mode n
      let U:=fun s=>(p s).2.1
      let S:=T/tau q L n
      ContinuousOn p (Icc (0:ℝ) S) ∧ (∀s∈Icc (0:ℝ) S,p s∈smallSaddleBox) ∧
        AbsolutelyContinuousOnInterval U 0 S ∧ ∀s∈Ioo (0:ℝ) S,
        |deriv U s-coordinateRate (p s)*U s|≤|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)| *ReferenceBox.width q L n := by
  have hrad:=div_pos hr.1.2.2.2.2.1 (by norm_num:(0:ℝ)<32)
  filter_upwards [BootstrapChartMaterial.eventually_chart_margins h3 (le_refl (0:ℝ)) hr.1.1 hrad.le] with L hco
  intro H T N n hq h B hg hp hT hTH hn mode hc
  let μ:=canonicalTags h mode
  let p:=shape h mode n
  let τ:=tau q L n
  let S:=T/τ
  have hτ:=tau_pos q L n
  have hS:0<S:=div_pos hT hτ
  have ht1:=hTH.trans hg.2.2.choose_spec.2.1.1.2
  have hm (s:ℝ) (hs:s∈Icc (0:ℝ) S):time 0 τ s∈Icc (0:ℝ) T:=by
    simp only [time,zero_add]
    exact ⟨mul_nonneg hτ.le hs.1,by simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2⟩
  obtain ⟨U₀,φ,h₀,haxes⟩:=hp mode
  obtain ⟨c,hDisk⟩:=BootstrapOriginalLowerData.chart_disks h h3 mode n haxes
  have hchart (t:ℝ) (ht:t∈Icc (0:ℝ) T):axes q L n μ t∈SourceQuietChartClosure.sourceBox:=by
    rw [BootstrapChartMaterial.canonical_axes h h3 mode n ⟨ht.1,ht.2.trans ht1⟩]
    exact BootstrapChartMaterial.source_box_of_chart hU hδ
      ((hg.2.2.choose_spec.2.1.2.2 mode n hn.le t ⟨ht.1,ht.2.trans hTH⟩).2.2.2.2.1 (hc t ht)).1
  obtain ⟨θ,hθ⟩:=SourceQuietChartPaths.exists_phase (axes q L n μ) (Icc (0:ℝ) T) hchart
  have hU':=on_unit h h3 mode
  have hd:=disk_properties h mode
  have hΩ₁:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hΩtop:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hZ:=(TransportedCanonicalReference.bounds (q:=q)
    (M:=(eLpNorm _ 1 volume).toReal+(eLpNorm _ (ENNReal.ofReal q) volume).toReal)
    zero_lt_one (by linarith only [h3]) hU'.1 hU'.2.1 hΩ₁ hΩtop le_rfl).1
  have hcar (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):=BootstrapChartMaterial.macro_carrier hg mode ⟨ht.1,ht.2.trans hTH⟩ hk
  have hsize (t:ℝ) (ht:t∈Icc (0:ℝ) T):=SourceChartPhysicalRadiusC1.bound_at (d_pos q L n) (fun i=>μ n i t)
    (fun i=>(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hU'.1 (hU'.2.2 n i).1 ((hd n i).1 ⊤) t ⟨ht.1,ht.2.trans ht1⟩).1)
    (fun _=>reference h mode t+(R L n:Plane)) (fun _=>C.δloc*R L n) (hcar t ht n hn.le)
    (hθ t ht).1 (hθ t ht).2.1 (hθ t ht).2.2.1 (hθ t ht).2.2.2.1 (hθ t ht).2.2.2.2
  have hrot:=hr.1.2.2.2.2.2.2.2.2.1
  have hj:=HierarchySourceStableBoundC1.bound hT ht1 h3 hco.1 hco.2.1 hr.1.1 hr.1.2.1.le
    (by positivity:0≤2*C.Crot) hrad (by linarith only [chart_gap_le_one hr]) hn.le (hco.2.2.2 n)
    (hU'.1.restrict hT.le ht1) (hU'.2.1.restrict ht1) hΩ₁ hΩtop μ (initial h mode)
    (fun k _ i=>(hU'.2.2 k i).1.restrict ht1) (Eventually.of_forall (congrFun (initial_partition h mode)))
    (fun k _ i=>(hd k i).1 1) (fun k _ i=>(hd k i).1 ⊤) (fun k _ i=>Eventually.of_forall (hd k i).2.1)
    (fun k _ i=>(hd k i).2.2.1) (fun k _ i=>(hd k i).2.2.2)
    (fun k _ i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hU'.2.2 k i).2.1 ht1)
    _ hZ.continuous.continuousOn hcar (fun t ht=>BootstrapArcMaterial.macro_centroid hg mode ⟨ht.1,ht.2.trans hTH⟩ hn.le)
    (fun t ht=>(hsize t ht).2) (fun t ht=>BootstrapChartMaterial.chart_variance hg mode hn.le ⟨ht.1,ht.2.trans hTH⟩ (hc t ht))
    c U₀ φ h₀ hDisk (fun s hs=>BootstrapChartMaterial.normalized_chart_carrier hg mode hn.le
      ⟨(hm s hs).1,(hm s hs).2.trans hTH⟩ (hc _ (hm s hs)))
    (fun s=>(p s).1) (fun s=>(p s).2.1) (fun s=>(p s).2.2) (fun s=>θ (time 0 τ s)) (fun s=>offset q L n μ (time 0 τ s))
    (fun s hs=>(hθ _ (hm s hs)).1) (fun s hs=>(hθ _ (hm s hs)).2.1) (fun s hs=>(hθ _ (hm s hs)).2.2.1)
    (fun s hs=>(hθ _ (hm s hs)).2.2.2.1) (fun s hs=>(hθ _ (hm s hs)).2.2.2.2)
  obtain ⟨_,_,hA,hUac,hV,_,hj,_⟩:=hj
  refine ⟨(hA.continuousOn.prodMk (hUac.continuousOn.prodMk hV.continuousOn)).mono Icc_subset_uIcc,?_,hUac,?_⟩
  · intro s hs
    obtain ⟨hA',hU',hV',_,_⟩:=hθ _ (hm s hs)
    change |(p s).1-1|≤1/16 at hA';change |(p s).2.1|≤1/16 at hU';change |(p s).2.2|≤1/16 at hV'
    exact ⟨⟨by linarith only [(abs_le.mp hA').1],by linarith only [(abs_le.mp hA').2]⟩,
      ⟨by linarith only [(abs_le.mp hU').1],(abs_le.mp hU').2⟩,⟨by linarith only [(abs_le.mp hV').1],(abs_le.mp hV').2⟩⟩
  · intro s hs
    have hb:=hj s hs
    have he:|deriv (fun z=>(p z).2.1) s-coordinateRate (p s)*(p s).2.1|≤
        HierarchySourceStableBoundC1.stableConstant (2*C.Crot)*ReferenceBox.width q L n:=by
      exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))).trans hb
    exact he.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold ReferenceBox.width;positivity [tau_pos q L n,h_pos L]))


theorem on_chart {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (P:ℝ) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) :
    ∀ᶠ L:ℝ in atTop,∀{H T ψ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants} {w:VortexState},Regime C B r h H → Prepared h P w ψ →
      0<T → T≤H → n<N → ∀mode:Fin 2,
      (∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) →
      let p:=shape h mode n
      let U:=fun s=>(p s).2.1
      let S:=T/tau q L n
      ContinuousOn p (Icc (0:ℝ) S) ∧ (∀s∈Icc (0:ℝ) S,p s∈smallSaddleBox) ∧
        AbsolutelyContinuousOnInterval U 0 S ∧ ∀s∈Ioo (0:ℝ) S,
        |deriv U s-coordinateRate (p s)*U s|≤|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)| *ReferenceBox.width q L n := by
  filter_upwards [on_chart_of_origin h3 hr hU hδ,BootstrapSectionChartOrigin.eventually_prepared h3 P] with L hgen hinit
  intro H T ψ N n hq h B w hg hp hT hTH hn
  exact hgen hg (hinit hp hn) hT hTH hn

end EulerLean.Patch.BootstrapSectionDelayResidual
