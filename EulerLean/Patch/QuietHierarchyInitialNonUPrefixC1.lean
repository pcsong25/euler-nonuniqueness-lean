import EulerLean.Patch.QuietHierarchyInitialDataC1
import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Vortex.SourceQuietChartInterior

/-!
# A genuine positive initial non-U prefix for each actual quiet candidate

The SAME selected Euler family and its original tags are retained. Literal
disk traces and genuine continuous monitors produce strict core, variance
and source-chart room on one positive physical prefix for each candidate.
The already constructed common macro time bounds that prefix. No narrower
unstable shooting-box nonexit, future carrier, phase path or monitor
certificate is assumed. Probability normalization keeps divisor ONE.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.QuietHierarchyInitialNonUPrefixC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

theorem chart_near {γ:ℝ→FullChartSmooth.AxesOffset} {u0:ℝ}
    (hγ:ContinuousOn γ (Icc (0:ℝ) 1)) (hu0:|u0|<1/16)
    (hInit:γ 0=FullChartSmooth.inverseTuple ((1,u0,0),(0,0))):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,
      γ t∈interior SourceQuietChartClosure.sourceBox ∧
      ∃A U V θ:ℝ,∃ξ:Plane,|A-1|<1/16 ∧ |U|<1/16 ∧ |V|<1/16 ∧ ‖ξ‖<1/16 ∧
        γ t=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=by
  let p0:FullChartSmooth.Parameters:=((1,u0,0),(0,0))
  have hBox:p0.1∈smallSaddleBox:=by
    refine ⟨by norm_num,?_,by norm_num⟩
    simpa only [p0,neg_div] using ⟨(abs_lt.mp hu0).1.le,(abs_lt.mp hu0).2.le⟩
  have hParam:=LocalChart.source_box_mem_parameterDomain 0 p0 hBox (by
    change |(0:ℝ)-0|≤Real.pi/8
    simp only [sub_self,abs_zero]
    positivity)
  have hPhys:γ 0∈LocalChart.physicalDomain 0:=by
    rw [hInit]
    exact LocalChart.inverseTuple_mem_physicalDomain 0 p0 hParam
  have hForward:ForwardChart.forward 0 (γ 0)=p0:=by
    rw [hInit]
    exact LocalChart.forward_inverseTuple_of_parameterDomain 0 p0 hParam
  have hCont:=hγ 0 ⟨le_rfl,zero_le_one⟩
  have hFC:ContinuousWithinAt (fun t=>ForwardChart.forward 0 (γ t)) (Icc (0:ℝ) 1) 0:=
    (ForwardChart.contDiffAt_forward 0 (γ 0)
      (LocalChart.physical_subset_forwardDomain 0 hPhys)).continuousAt.comp_continuousWithinAt hCont
  have hInterior:γ 0∈interior SourceQuietChartClosure.sourceBox:=by
    rw [hInit]
    exact SourceQuietChartInterior.inverse_mem_interior p0 (by norm_num [p0]) hu0
      (by norm_num [p0]) (by norm_num [p0])
  have hNearPhys:=hCont.eventually ((LocalChart.isOpen_physicalDomain 0).mem_nhds hPhys)
  have hNearInt:=hCont.eventually (isOpen_interior.mem_nhds hInterior)
  have hA:=((hFC.fst.fst.sub continuousWithinAt_const).abs).eventually
    (gt_mem_nhds (show |(ForwardChart.forward 0 (γ 0)).1.1-1|<(1/16:ℝ) by rw [hForward];norm_num [p0]))
  have hU:=(hFC.fst.snd.fst.abs).eventually
    (gt_mem_nhds (show |(ForwardChart.forward 0 (γ 0)).1.2.1|<(1/16:ℝ) by simpa only [hForward,p0] using hu0))
  have hV:=(hFC.fst.snd.snd.abs).eventually
    (gt_mem_nhds (show |(ForwardChart.forward 0 (γ 0)).1.2.2|<(1/16:ℝ) by rw [hForward];norm_num [p0]))
  have hξ:=(hFC.snd.snd.norm).eventually
    (gt_mem_nhds (show ‖(ForwardChart.forward 0 (γ 0)).2.2‖<(1/16:ℝ) by rw [hForward];norm_num [p0]))
  filter_upwards [hNearPhys,hNearInt,hA,hU,hV,hξ] with t ht hi ha hu hv hξt
  refine ⟨hi,(ForwardChart.forward 0 (γ t)).1.1,(ForwardChart.forward 0 (γ t)).1.2.1,
    (ForwardChart.forward 0 (γ t)).1.2.2,(ForwardChart.forward 0 (γ t)).2.1,
    (ForwardChart.forward 0 (γ t)).2.2,ha,hu,hv,hξt,?_⟩
  exact (LocalChart.inverseTuple_forward 0 (γ t) ht).symm

theorem exists_prefix {q L B δ r C:ℝ} {N:ℕ} {hq:1<q}
    (_hr:0<r) (hC:1≤C)
    (hb:∀n:ℕ,B*Scales.ReferenceBox.width q L n<1/16)
    (hEta:∀n:ℕ,Scales.eta q L n<r)
    {e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq (initial q L B p)}
    (he:TagData e) (hPrefix:QuietHierarchyInitialCarrier.PrefixData e δ):
    ∃M:ℝ,0≤M ∧
      (∀p:Parameters q L B N,(eLpNorm (initial q L B p) 1 volume).toReal+
        (eLpNorm (initial q L B p) (ENNReal.ofReal q) volume).toReal≤M) ∧
      0<QuietHierarchyInitialCarrier.prefixTime q L δ M N ∧
      QuietHierarchyInitialCarrier.prefixTime q L δ M N≤1 ∧
      ∀p:Parameters q L B N,∃tp:ℝ,0<tp ∧ tp≤QuietHierarchyInitialCarrier.prefixTime q L δ M N ∧
      ∀t∈Icc (0:ℝ) tp,∀n:Fin (N+1),
        let μ:=fun i:Fin 4=>FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i))
        let μ0:=fun i:Fin 4=>TranslatedDiskLp.density (radii q L (n,i)) (centers q L B p (n,i))
        let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e p).vorticity s))
        let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ i t))
        SourceSupportRadiusContinuity.rawRadius μ0 F (ClusterCorrectedTransport.centers μ) t<r*Scales.d q L n ∧
        (∑i:Fin 4,variance (μ i t))<8*C*(Scales.a q L n)^2 ∧
        CenteredChart.axesCLM y∈interior SourceQuietChartClosure.sourceBox ∧
        (∃A U V θ:ℝ,∃ξ:Plane,|A-1|<1/16 ∧ |U|<1/16 ∧ |V|<1/16 ∧ ‖ξ‖<1/16 ∧
          CenteredChart.axesCLM y=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) ∧
        ∀i:Fin 4,
          (∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (center (μ i t)) (r*Scales.d q L n)→μ i t x=0) ∧
          (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
            (TransportedCanonicalReference.reference 1 (e p).vorticity t+(Scales.R L n:Plane))
            (3*δ*Scales.R L n/4)→μ i t x=0):=by
  classical
  obtain ⟨_,_,M,hM,hBound,hTime,hTime1,hMacro⟩:=hPrefix
  refine ⟨M,hM,hBound,hTime,hTime1,?_⟩
  intro p
  let μ:=fun (n:Fin (N+1)) (i:Fin 4)=>FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i))
  let μ0:=fun (n:Fin (N+1)) (i:Fin 4)=>TranslatedDiskLp.density (radii q L (n,i)) (centers q L B p (n,i))
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e p).vorticity s))
  let core:=fun n=>SourceSupportRadiusContinuity.rawRadius (μ0 n) F (ClusterCorrectedTransport.centers (μ n))
  let γ:=fun (n:Fin (N+1)) t=>CenteredChart.axesCLM
    (fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n i t)))
  have hRegular (n:Fin (N+1)):
      ContinuousOn (core n) (Icc (0:ℝ) 1) ∧
      ContinuousOn (fun t=>∑i:Fin 4,variance (μ n i t)) (Icc (0:ℝ) 1) ∧
      ContinuousOn (γ n) (Icc (0:ℝ) 1) ∧
      ∀t∈Icc (0:ℝ) 1,∀R≥0,core n t≤R ↔
        ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ n i t)) R→μ n i t x=0:=by
    have hDisk (i:Fin 4):μ0 n i=InitialClusterEnergy.translatedDensity (Scales.a q L n) (centers q L B p (n,i)):=by
      funext x
      simp only [μ0,radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
    have hMonitor:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L n)
      (he p).1 (he p).2.1
      (TranslatedDiskLp.memLp_finiteDensity _ _ _ _ 1) (TranslatedDiskLp.memLp_finiteDensity _ _ _ _ ⊤)
      (μ n) (μ0 n) (fun i=>((he p).2.2.2.2 (n,i)).1)
      (fun i=>TranslatedDiskLp.memLp _ _ 1) (fun i=>TranslatedDiskLp.memLp _ _ ⊤)
      (fun i=>Eventually.of_forall fun x=>(InitialClusterEnergy.translatedDensity_nonneg_le _ _ x).1)
      (fun i=>by rw [hDisk i];exact InitialClusterEnergy.integral_translatedDensity (Scales.a_pos q L n) _)
      (fun i=>by rw [hDisk i];exact InitialClusterEnergy.hasCompactSupport_translatedDensity (Scales.a_pos q L n) _)
      (fun i=>((he p).2.2.2.2 (n,i)).2.2.1) (Scales.R L n:Plane)
    dsimp only at hMonitor
    obtain ⟨_,_,hCoreC,_,hCoreIff,_,_,hVarC,_,hYC,_,_,_,_⟩:=hMonitor
    exact ⟨hCoreC,hVarC,CenteredChart.axesCLM.continuous.comp_continuousOn hYC,hCoreIff⟩
  have hNear (n:Fin (N+1)):
      ∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,
        core n t<r*Scales.d q L n ∧ (∑i:Fin 4,variance (μ n i t))<8*C*(Scales.a q L n)^2 ∧
        γ n t∈interior SourceQuietChartClosure.sourceBox ∧
        ∃A U V θ:ℝ,∃ξ:Plane,|A-1|<1/16 ∧ |U|<1/16 ∧ |V|<1/16 ∧ ‖ξ‖<1/16 ∧
          γ n t=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=by
    have hCore0:core n 0≤Scales.a q L n:=
      ((hRegular n).2.2.2 0 ⟨le_rfl,zero_le_one⟩ _ (Scales.a_pos q L n).le).mpr
        (fun i=>Eventually.of_forall (QuietHierarchyInitialDataC1.core_carrier he p n i))
    have hCoreStrict:core n 0<r*Scales.d q L n:=hCore0.trans_lt (by
      simpa only [Scales.a,mul_comm] using mul_lt_mul_of_pos_left (hEta n) (Scales.d_pos q L n))
    have hVar0:(∑i:Fin 4,variance (μ n i 0))<8*C*(Scales.a q L n)^2:=by
      rw [(QuietHierarchyInitialDataC1.moments he p n).2]
      have ha:0<(Scales.a q L n)^2:=sq_pos_of_pos (Scales.a_pos q L n)
      have hh:=mul_le_mul_of_nonneg_right hC ha.le
      nlinarith only [ha,hh]
    have hChart:=QuietHierarchyInitialDataC1.actual_initial_chart he hb p n
    have hChartNear:=chart_near (hRegular n).2.2.1
      ((p.property n).trans_lt (hb n)) hChart.2.1
    filter_upwards [((hRegular n).1 0 ⟨le_rfl,zero_le_one⟩).eventually (gt_mem_nhds hCoreStrict),
      ((hRegular n).2.1 0 ⟨le_rfl,zero_le_one⟩).eventually (gt_mem_nhds hVar0),hChartNear] with t hc hv hch
    exact ⟨hc,hv,hch⟩
  have hAll:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,∀n:Fin (N+1),
      core n t<r*Scales.d q L n ∧ (∑i:Fin 4,variance (μ n i t))<8*C*(Scales.a q L n)^2 ∧
      γ n t∈interior SourceQuietChartClosure.sourceBox ∧
      ∃A U V θ:ℝ,∃ξ:Plane,|A-1|<1/16 ∧ |U|<1/16 ∧ |V|<1/16 ∧ ‖ξ‖<1/16 ∧
        γ n t=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=Filter.eventually_all.mpr hNear
  obtain ⟨ε,hε,hεall⟩:=Metric.mem_nhdsWithin_iff.mp hAll
  let tp:=min (QuietHierarchyInitialCarrier.prefixTime q L δ M N) (ε/2)
  have htp:0<tp:=lt_min hTime (half_pos hε)
  have htptime:tp≤QuietHierarchyInitialCarrier.prefixTime q L δ M N:=min_le_left _ _
  have htpε:tp<ε:=(min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨tp,htp,htptime,?_⟩
  intro t ht n
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans (htptime.trans hTime1)⟩
  have hh:=hεall ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using ht.2.trans_lt htpε,ht1⟩ n
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,?_⟩
  intro i
  have hCoreCarrier:=((hRegular n).2.2.2 t ht1 _
    (SourceSupportRadiusContinuity.rawRadius_nonneg (μ0 n) F (ClusterCorrectedTransport.centers (μ n)) t)).mp le_rfl i
  constructor
  · filter_upwards [hCoreCarrier] with x hx hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_ball hh.1 hin))
  · simpa only [QuietHierarchyInitialCarrier.tag,radii,dif_pos (Nat.le_of_lt_succ n.isLt),Fin.eta] using
      (hMacro p t ⟨ht.1,ht.2.trans htptime⟩ n (Nat.le_of_lt_succ n.isLt) i).1

end EulerLean.Patch.QuietHierarchyInitialNonUPrefixC1
