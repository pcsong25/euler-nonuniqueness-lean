import EulerLean.Patch.BootstrapOutgoingPairRemote
import EulerLean.Patch.ActualReceiverDonorPoleDistanceC1
import EulerLean.Patch.OutgoingSharpStagePaymentC1
import Batteries.Tactic.OpenPrivate

/-! The exterior pole and every density Taylor segment use the same
unit-time history, including the initial and terminal section times. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentPole
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 CanonicalSpatialRescaling
open private macro_taylor_geometry from EulerLean.Patch.OutgoingSharpStagePaymentC1
open private macro_upper from EulerLean.Patch.ActualReceiverDonorPoleDistanceC1
open scoped ENNReal
variable {q L H tin t:ℝ} {N k:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

theorem confined (hg:Regime C B r h H) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L)
    (hsmall:136*Scales.h L^beta q<C.δloc) (hk:k≤N)
    (hout:outgoing q L N k H C.hStar C.Rout (tags h)=some tin) (ht:t∈Icc tin H) :
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L k) (canonicalTags h 1 k) tin
    c t∈Metric.closedBall (reference h 1 t+(R L k:Plane)) (2*C.δloc*R L k) := by
  have hH:=hg.2.2.choose_spec.2.1.1
  have htin:=BootstrapOutgoingPairGeometry.entry_mem hg hk hout
  dsimp only
  by_cases he:t=tin
  · subst t
    rw [(BootstrapOutgoingPairRemote.exterior_path hg hk hout).1]
    apply Metric.closedBall_subset_closedBall (show C.δloc*R L k≤2*C.δloc*R L k by
      nlinarith only [mul_pos hg.2.1.1.1 (R_pos L k)])
    have hm:SourceMeanCenter.center (canonicalTags h 1 k) tin=
        SourceRigidResidual.mean (fun i=>center (canonicalTags h 1 k i tin)):=by
      simp only [SourceMeanCenter.center,SourceMeanCenter.mean,ClusterCorrectedTransport.centers,
        SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,
        Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
      exact inv_mul_eq_div _ _
    rw [hm]
    exact NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i=>center (canonicalTags h 1 k i tin))
      (BootstrapArcMaterial.macro_centroid hg 1 htin hk)
  · have hH0:0<H:=(htin.1.trans_lt (lt_of_le_of_ne ht.1 (Ne.symm he))).trans_le ht.2
    obtain ⟨hf,hw,htag⟩:=on_unit h hg.1 1
    have hi (n:ℕ) (i:Fin 4):=disk_properties h 1 n i
    have hZ:=reference_on_prefix h hg.1 1 hH0 hH.2
    have hExt:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix hH0 hH.2 hf hw
      (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
      (Gamma q L k) (canonicalTags h 1 k) (initial h 1 k) (fun i=>(htag k i).1)
      (fun i=>(hi k i).1 1) (fun i=>(hi k i).1 ⊤) (fun i=>(hi k i).2.2.2) (fun i=>(htag k i).2.1) htin
    have hh:=HierarchyExteriorReferenceConfinementC1.bound hH0 hH.2 hg.1 hL hScale hg.2.1.1.1 hg.2.1.1.2.1.le
      hsmall hk htin (hf.restrict hH.1 hH.2) (hw.restrict hH.2) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
      (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (canonicalTags h 1) (initial h 1)
      (fun n _ i=>((htag n i).1).restrict hH.2) (EventuallyEq.of_eq (initial_partition h 1))
      (fun n _ i=>(hi n i).1 1) (fun n _ i=>(hi n i).1 ⊤) (fun n _ i=>Eventually.of_forall (hi n i).2.1)
      (fun n _ i=>(hi n i).2.2.1) (fun i=>(hi k i).2.2.2)
      (fun i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (htag k i).2.1 hH.2)
      (fun s hs n hn i=>by rw [hZ s hs];exact BootstrapChartMaterial.macro_carrier hg 1 hs hn i) t ht
    have hs:t∈Icc (0:ℝ) H:=⟨htin.1.trans ht.1,ht.2⟩
    have hb:=Metric.ball_subset_closedBall hh.2
    rw [hZ t hs,hExt t hs] at hb
    exact hb

theorem geometry (hg:Regime C B r h H) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L)
    (hsmall:136*Scales.h L^beta q<C.δloc) (hk:k+1≤N)
    (hout:outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin) (ht:t∈Icc tin H)
    {a:ℝ} (ha:0<a) (hsize:8*((d q L (k+1))*(a/2))≤C.δloc*R L (k+1))
    (X:Plane) (hx:X∈Metric.closedBall (reference h 1 t+(R L k:Plane)) (2*C.δloc*R L k)) :
    let dR:=d q L k
    let μ:=canonicalTags h 1
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L (k+1)) (μ (k+1)) tin t
    let b:=dR⁻¹ • c
    let D:=‖dR⁻¹ • X-b‖
    0<D ∧ R L k/2≤D*dR ∧ D*dR≤2*R L k ∧
      (∀i,‖center (density dR 1 (μ (k+1) i t))-b‖≤D/2) ∧ 8*(sigma q L k*(a/2))≤D := by
  let dR:=d q L k
  let μ:=canonicalTags h 1
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L (k+1)) (μ (k+1)) tin t
  let D:=‖dR⁻¹ • X-dR⁻¹ • c‖
  have hd:=d_pos q L k
  have hδ:=hg.2.1.1.1
  have hδmax:=hg.2.1.1.2.1.le
  have hSR:=StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self k)
  have hcar:=confined hg hL hScale hsmall hk hout ht
  have hlow:=StoppedHierarchySeparation.ordered_ball_gap hδ.le hδmax (R_pos L k).le (R_pos L (k+1)).le hSR
    (reference h 1 t) X c hx hcar
  have hupp:=macro_upper hδmax (R_pos L k).le (R_pos L (k+1)).le hSR (reference h 1 t) X c hx hcar
  have hnorm:D*dR=‖X-c‖:=by
    dsimp only [D,dR]
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    field_simp
  have htH:t∈Icc (0:ℝ) H:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hk hout).1.trans ht.1,ht.2⟩
  have hh (i:Fin 4):=macro_taylor_geometry hδ.le hδmax (R_pos L k) (R_pos L (k+1)).le hSR hd
    (mul_pos (d_pos q L (k+1)) (half_pos ha)) hsize (reference h 1 t) X c (center (μ (k+1) i t)) hx hcar
    (BootstrapArcMaterial.macro_centroid hg 1 htH hk i)
  refine ⟨(hh 0).2.1,hnorm ▸ hlow,hnorm ▸ hupp,fun i=>?_,?_⟩
  · rw [(SourceProbabilityMoments.centroid hd ((BootstrapArcMaterial.probability_at hg 1 htH (k+1) i).1 ⊤)
      (BootstrapChartMaterial.macro_carrier hg 1 htH hk i)).2.2]
    exact (hh i).2.2.1
  · exact (le_of_eq (by change 8*((d q L (k+1)/dR)*(a/2))=8*(d q L (k+1)*(a/2)/dR);ring)).trans (hh 0).2.2.2

end EulerLean.Patch.BootstrapAdjacentPole
