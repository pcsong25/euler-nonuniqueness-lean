import EulerLean.Patch.TriggeredHierarchyInitialChartC1
import EulerLean.Patch.QuietHierarchyInitialNonUPrefixC1

/-!
# A genuine positive initial non-U prefix of the same triggered history

Printed69. Only strictly lower indices start in the quiet source chart;
the rotated top index is excluded. Original canonical transport supplies
continuous actual core/variance/centroid monitors before a finite initial
prefix is chosen. No macro prefix, future carrier, chart path, moment law,
angle-uniform time, unstable-box nonexit or later quiet equality is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialNonUPrefixC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem exists_prefix {q L B r C:ℝ} {N:ℕ} {hq:1<q}
    (_hr:0<r) (hC:1≤C)
    (hb:∀k:ℕ,B*Scales.ReferenceBox.width q L k<1/16)
    (hEta:∀n:Fin (N+1),(n:ℕ)<N→Scales.eta q L n<r)
    (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ):
    ∃tp:ℝ,0<tp ∧ tp≤1 ∧ ∀t∈Icc (0:ℝ) tp,∀n:Fin (N+1),(n:ℕ)<N→
      let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i
      let μ0:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ n i
      let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e ψ).vorticity s))
      let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ i t))
      SourceSupportRadiusContinuity.rawRadius μ0 F (ClusterCorrectedTransport.centers μ) t<r*Scales.d q L n ∧
      (∑i:Fin 4,variance (μ i t))<8*C*(Scales.a q L n)^2 ∧
      CenteredChart.axesCLM y∈interior SourceQuietChartClosure.sourceBox ∧
      (∃A U V θ:ℝ,∃ξ:Plane,|A-1|<1/16 ∧ |U|<1/16 ∧ |V|<1/16 ∧ ‖ξ‖<1/16 ∧
        CenteredChart.axesCLM y=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) ∧
      ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (center (μ i t)) (r*Scales.d q L n)→μ i t x=0:=by
  classical
  let μ:=fun (n:Fin (N+1)) (i:Fin 4)=>TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i
  let μ0:=fun (n:Fin (N+1)) (i:Fin 4)=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ n i
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e ψ).vorticity s))
  let core:=fun n=>SourceSupportRadiusContinuity.rawRadius (μ0 n) F (ClusterCorrectedTransport.centers (μ n))
  let γ:=fun (n:Fin (N+1)) t=>CenteredChart.axesCLM
    (fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n i t)))
  have hData:=TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  dsimp only at hData
  obtain ⟨hFlow,hTotal,hTotal1,hTotalTop,_,hTr,hInitial,_⟩:=hData
  have hRegular (n:Fin (N+1)):
      ContinuousOn (core n) (Icc (0:ℝ) 1) ∧
      ContinuousOn (fun t=>∑i:Fin 4,variance (μ n i t)) (Icc (0:ℝ) 1) ∧
      ContinuousOn (γ n) (Icc (0:ℝ) 1) ∧
      ∀t∈Icc (0:ℝ) 1,∀R≥0,core n t≤R ↔
        ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ n i t)) R→μ n i t x=0:=by
    have hN:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
    have hMonitor:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L n)
      hFlow hTotal hTotal1 hTotalTop (μ n) (μ0 n) (hTr n)
      (fun i=>(hInitial n hN i).1) (fun i=>(hInitial n hN i).2.1)
      (fun i=>(hInitial n hN i).2.2.1) (fun i=>(hInitial n hN i).2.2.2.1)
      (fun i=>(hInitial n hN i).2.2.2.2.1) (fun i=>(hInitial n hN i).2.2.2.2.2) (0:Plane)
    dsimp only at hMonitor
    obtain ⟨_,_,hCoreC,_,hCoreIff,_,_,hVarC,_,hYC,_,_,_,_⟩:=hMonitor
    exact ⟨hCoreC,hVarC,CenteredChart.axesCLM.continuous.comp_continuousOn hYC,hCoreIff⟩
  have hNear (n:Fin (N+1)):
      ∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,(n:ℕ)<N→
        core n t<r*Scales.d q L n ∧ (∑i:Fin 4,variance (μ n i t))<8*C*(Scales.a q L n)^2 ∧
        γ n t∈interior SourceQuietChartClosure.sourceBox ∧
        ∃A U V θ:ℝ,∃ξ:Plane,|A-1|<1/16 ∧ |U|<1/16 ∧ |V|<1/16 ∧ ‖ξ‖<1/16 ∧
          γ n t=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=by
    by_cases hn:(n:ℕ)<N
    · have hChart:=TriggeredHierarchyInitialChartC1.lower_initial_chart p v he hb ψ n hn
      have hCore0:core n 0≤Scales.a q L n:=
        ((hRegular n).2.2.2 0 ⟨le_rfl,zero_le_one⟩ _ (Scales.a_pos q L n).le).mpr
          (fun i=>Eventually.of_forall (hChart.1 i).2.2.2.2.2.2.2.2.1)
      have hCoreStrict:core n 0<r*Scales.d q L n:=hCore0.trans_lt (by
        simpa only [Scales.a,mul_comm] using mul_lt_mul_of_pos_left (hEta n hn) (Scales.d_pos q L n))
      have hVar0:(∑i:Fin 4,variance (μ n i 0))<8*C*(Scales.a q L n)^2:=by
        have hV (i:Fin 4):variance (μ n i 0)=(Scales.a q L n)^2/2:=(hChart.1 i).2.2.2.2.2.2.1
        simp only [hV,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
        have ha:0<(Scales.a q L n)^2:=sq_pos_of_pos (Scales.a_pos q L n)
        nlinarith [mul_le_mul_of_nonneg_right hC ha.le]
      have hChartNear:=QuietHierarchyInitialNonUPrefixC1.chart_near (hRegular n).2.2.1
        ((p.property n).trans_lt (hb n)) hChart.2.1
      filter_upwards [((hRegular n).1 0 ⟨le_rfl,zero_le_one⟩).eventually (gt_mem_nhds hCoreStrict),
        ((hRegular n).2.1 0 ⟨le_rfl,zero_le_one⟩).eventually (gt_mem_nhds hVar0),hChartNear] with t hc hv hch
      exact fun _=>⟨hc,hv,hch⟩
    · exact Eventually.of_forall (fun _ ht=>False.elim (hn ht))
  have hAll:=Filter.eventually_all.mpr hNear
  obtain ⟨ε,hε,hεall⟩:=Metric.mem_nhdsWithin_iff.mp hAll
  let tp:=min 1 (ε/2)
  have htp:0<tp:=lt_min zero_lt_one (half_pos hε)
  have htp1:tp≤1:=min_le_left _ _
  have htpε:tp<ε:=(min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨tp,htp,htp1,?_⟩
  intro t ht n hn
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans htp1⟩
  have hh:=hεall ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using ht.2.trans_lt htpε,ht1⟩ n hn
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,?_⟩
  intro i
  have hCoreCarrier:=((hRegular n).2.2.2 t ht1 _
    (SourceSupportRadiusContinuity.rawRadius_nonneg (μ0 n) F (ClusterCorrectedTransport.centers (μ n)) t)).mp le_rfl i
  filter_upwards [hCoreCarrier] with x hx hout
  exact hx (fun hin=>hout (Metric.closedBall_subset_ball hh.1 hin))

end EulerLean.Patch.TriggeredHierarchyInitialNonUPrefixC1
