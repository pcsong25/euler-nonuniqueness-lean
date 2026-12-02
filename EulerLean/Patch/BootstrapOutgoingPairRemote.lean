import EulerLean.Patch.BootstrapOutgoingPairGeometry
import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.HierarchyOutgoingRemoteRegionC1
import EulerLean.Patch.CanonicalClusterExteriorReferenceRestrictionC1

/-! The anchored exterior comparison path in Lemma 5.3 is the path of the
original Euler history after removal of its four signed tags. Its numerical
derivative budget holds on the very same stopped outgoing window. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingPairRemote
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales BootstrapFinitePair
open BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41 SourceNormalizationJetsC1
open scoped ENNReal

variable {q L H : ℝ} {N n : ℕ} {hq : 1<q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem exterior_path (hg : Regime C B r h H) (hn : n≤N) {tin : ℝ}
    (hout : outgoing q L N n H C.hStar C.Rout (tags h)=some tin) :
    let Ω:=(h.evolution 1).vorticity
    let μ:=canonicalTags h 1 n
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Gamma q L n*strength j) μ
      (fun t=>canonicalVelocity (Ω t))
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 Ω (Gamma q L n) μ tin
    c tin=SourceMeanCenter.center μ tin ∧ AbsolutelyContinuousOnInterval c 0 1 ∧
      ContinuousOn c (Icc 0 1) ∧ ContDiffOn ℝ 1 c (Ioo 0 1) ∧
      ∀t∈Ioo (0:ℝ) 1,HasDerivAt c (V t (c t)) t := by
  have hf:=on_unit h hg.1 1
  have hp:=BootstrapOutgoingPairGeometry.entry_mem hg hn hout
  exact (CanonicalClusterExteriorReferenceC1.source_data (by norm_num : (0:ℝ)<1)
    hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (Gamma q L n) (canonicalTags h 1 n) (initial h 1 n) (fun i=>(hf.2.2 n i).1)
    (fun i=>(disk_properties h 1 n i).1 1) (fun i=>(disk_properties h 1 n i).1 ⊤)
    (fun i=>(disk_properties h 1 n i).2.2.2) (fun i=>(hf.2.2 n i).2.1)
    ⟨hp.1,hp.2.trans hg.2.2.choose_spec.2.1.1.2⟩).2.2.2.2

theorem on_window (hg:Regime C B r h H) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*alpha q*L) (hSmall:136*Scales.h L^beta q<C.δloc)
    (hCoreScale:2*d q L n≤C.δloc*R L n) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hn:n≤N) {tin S:ℝ} (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tin)
    (hS:0≤S) (hEnd:tin+tau q L n*S≤H) :
    let Ω:=(h.evolution 1).vorticity
    let μ:=canonicalTags h 1 n
    let τ:=tau q L n
    let dₙ:=d q L n
    let ρ:=pairRadius h n tin
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 Ω (Gamma q L n) μ tin
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Gamma q L n*strength j) μ
      (fun t=>canonicalVelocity (Ω t))
    let W:=fun s=>Metric.closedBall (reference h 1 (time tin τ s)+(R L n:Plane)) (2*C.δloc*R L n)
    0<Md ∧ Md*S≤1 ∧ ∀s∈Ioo (0:ℝ) S,
      let t:=time tin τ s
      τ*HierarchyRemoteClockCapsC1.gradientCap q L≤Md ∧
      τ*dₙ*HierarchyRemoteClockCapsC1.hessianCap q L n≤Md ∧
      Convex ℝ (W s) ∧ (∀i:Fin 4,Metric.closedBall (TransportMoment.centroid (μ i) t) (2*(dₙ*ρ))⊆W s) ∧
      c t∈W s ∧ ∀x∈W s,ContDiffAt ℝ 2 (V t) x ∧
        ‖fderiv ℝ (V t) x‖≤HierarchyRemoteClockCapsC1.gradientCap q L ∧
        ‖fderiv ℝ (fderiv ℝ (V t)) x‖≤HierarchyRemoteClockCapsC1.hessianCap q L n ∧
        τ*‖fderiv ℝ (V t) x‖+τ*dₙ*‖fderiv ℝ (fderiv ℝ (V t)) x‖≤Md := by
  have hf:=on_unit h hg.1 1
  have hH:H∈Icc (0:ℝ) 1:=hg.2.2.choose_spec.2.1.1
  have htin:=BootstrapOutgoingPairGeometry.entry_mem hg hn hout
  have hτ:=tau_pos q L n
  have hδ:=hg.2.1.1.2.1.le
  have hDur:=HierarchyRemoteClockCapsC1.stage_duration htin.1 hS hEnd hH.2
  refine ⟨hDur.1,hDur.2.2 (by linarith only [hSmall,hδ]),?_⟩
  intro s hs
  have ht:tin+tau q L n*s∈Icc (0:ℝ) H:=⟨add_nonneg htin.1 (mul_nonneg hτ.le hs.1.le),
    (add_le_add_right (mul_le_mul_of_nonneg_left hs.2.le hτ.le) tin).trans hEnd⟩
  have hHp:0<H:=(add_pos_of_nonneg_of_pos htin.1 (mul_pos hτ hs.1)).trans_le ht.2
  have hgeom:=SourceCanonicalCompanionSharp.pair_geometry hg hArc hcone hn htin le_rfl hout
  have hr:pairRadius h n tin≤1:=hgeom.radius_le.trans (by norm_num)
  have hd:=d_pos q L n
  have hrc:2*(d q L n*pairRadius h n tin)≤C.δloc*R L n:=by
    have hb:=mul_le_mul_of_nonneg_left hr hd.le
    linarith only [hb,hCoreScale]
  have hdisk:=disk_properties h 1
  have hZ:=reference_on_prefix h hg.1 1 hHp hH.2
  have hExt:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix hHp hH.2 hf.1 hf.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (Gamma q L n) (canonicalTags h 1 n) (initial h 1 n) (fun i=>(hf.2.2 n i).1)
    (fun i=>(hdisk n i).1 1) (fun i=>(hdisk n i).1 ⊤) (fun i=>(hdisk n i).2.2.2)
    (fun i=>(hf.2.2 n i).2.1) htin
  have hRaw:=HierarchyOutgoingRemoteRegionC1.source_data hHp hH.2 hg.1 hL hScale hg.2.1.1.1 hδ
    hSmall hn hS htin.1 hEnd (hf.1.restrict hH.1 hH.2) (hf.2.1.restrict hH.2)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (canonicalTags h 1) (initial h 1) (fun k _ i=>((hf.2.2 k i).1).restrict hH.2)
    (Eventually.of_forall fun x=>congrFun (initial_partition h 1) x)
    (fun k _ i=>(hdisk k i).1 1) (fun k _ i=>(hdisk k i).1 ⊤)
    (fun k _ i=>Eventually.of_forall (hdisk k i).2.1) (fun k _ i=>(hdisk k i).2.2.1)
    (fun i=>(hdisk n i).2.2.2)
    (fun i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hf.2.2 n i).2.1 hH.2)
    (fun t htime k hk i=>by rw [hZ t htime];exact BootstrapChartMaterial.macro_carrier hg 1 htime hk i)
    (fun _=>pairRadius h n tin) (fun _ _=>hrc)
  have hAt:=(hRaw.2.2.2.2 s (Ioo_subset_Icc_self hs)).2
  dsimp only at hAt ⊢
  rw [hZ _ ht,hExt _ ht] at hAt
  exact ⟨hRaw.2.2.1,hRaw.2.2.2.1,hAt.1,hAt.2.1,hAt.2.2.1,fun x hx=>
    ⟨(hAt.2.2.2 x hx).1,(hAt.2.2.2 x hx).2.2.2⟩⟩

end EulerLean.Patch.BootstrapOutgoingPairRemote
