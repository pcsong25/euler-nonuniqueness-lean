import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
import EulerLean.Vortex.SourceQuietChartClosure

/-!
# Actual initial source chart of the lower triggered tags

Printed69. Only physical time zero and indices STRICTLY below the
rotated top index are compared with the original quiet disks. Actual
weighted first/square integrability precedes normalization and chart use.
The density divisor is ONE; no quiet evolution or later equality is used.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialChartC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic
open QuietHierarchyEulerParameterFamily (Parameters radii)
open scoped ENNReal Topology

theorem lower_disk {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ)
    (n:Fin (N+1)) (hn:(n:ℕ)<N) (i:Fin 4):
    TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i 0=
      InitialClusterEnergy.translatedDensity (Scales.a q L n)
        (QuietHierarchyEulerParameterFamily.centers q L B p (n,i)):=by
  have hTrace:=((he ψ).2.2.2.2 (n,i)).2.1
  have hh:=hTrace.trans (TriggeredHierarchyInitialData.lower_initial_eq p v ψ n hn i).2
  funext x
  simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos (Nat.le_of_lt_succ n.isLt),
    radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using congrFun hh x

theorem lower_initial_chart {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e)
    (hb:∀k:ℕ,B*Scales.ReferenceBox.width q L k<1/16)
    (ψ:ℝ) (n:Fin (N+1)) (hn:(n:ℕ)<N):
    let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i 0
    let d:=Scales.d q L n
    let η:=Scales.eta q L n
    let ρ:=fun i=>CanonicalSpatialRescaling.density d 1 (μ i)
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun y:Plane=>ρ i y • y) volume ∧
      Integrable (fun x:Plane=>μ i x*‖x-center (μ i)‖^2) volume ∧
      Integrable (fun y:Plane=>ρ i y*‖y-center (ρ i)‖^2) volume ∧
      center (μ i)=QuietHierarchyEulerParameterFamily.centers q L B p (n,i) ∧
      center (ρ i)=d⁻¹ •center (μ i) ∧
      variance (μ i)=(Scales.a q L n)^2/2 ∧ variance (ρ i)=η^2/2 ∧
      (∀x:Plane,x∉Metric.closedBall (center (μ i)) (Scales.a q L n)→μ i x=0) ∧
      (∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (ρ i)) η→ρ i y=0)) ∧
    CenteredChart.axesCLM (fun i=>center (ρ i))=
      FullChartSmooth.inverseTuple ((1,p.val n,0),(0,0)) ∧
    CenteredChart.axesCLM (fun i=>center (ρ i))∈SourceQuietChartClosure.sourceBox ∧
    (∑i:Fin 4,variance (ρ i))=2*η^2:=by
  dsimp only
  let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i 0
  let d:=Scales.d q L n
  let η:=Scales.eta q L n
  let ρ:=fun i=>CanonicalSpatialRescaling.density d 1 (μ i)
  have hd:0<d:=Scales.d_pos q L n
  have ha:0<Scales.a q L n:=Scales.a_pos q L n
  have hDisk (i:Fin 4):μ i=InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (QuietHierarchyEulerParameterFamily.centers q L B p (n,i)):=lower_disk p v he ψ n hn i
  have hCenter (i:Fin 4):center (μ i)=QuietHierarchyEulerParameterFamily.centers q L B p (n,i):=by
    rw [hDisk i];exact InitialClusterEnergy.center_translatedDensity ha _
  have hVar (i:Fin 4):variance (μ i)=(Scales.a q L n)^2/2:=by
    rw [hDisk i];exact (InitialClusterEnergy.variance_translatedDensity ha _).2
  have hCore (i:Fin 4) (x:Plane) (hx:x∉Metric.closedBall (center (μ i)) (Scales.a q L n)):
      μ i x=0:=by
    rw [hCenter i] at hx
    rw [hDisk i]
    exact InitialClusterEnergy.translatedDensity_zero_of_notMem
      (fun h=>hx (Metric.ball_subset_closedBall h))
  have hTop (i:Fin 4):MemLp (μ i) ⊤ volume:=by
    rw [hDisk i];exact InitialClusterEnergy.memLp_translatedDensity _ _ _
  have hPos (i:Fin 4):∀ᵐx∂(volume:Measure Plane),0≤μ i x:=Eventually.of_forall (fun x=>by
    rw [hDisk i];exact (InitialClusterEnergy.translatedDensity_nonneg_le _ _ _).1)
  have hMom (i:Fin 4):=SourceProbabilityMoments.centered_moment hd (hTop i)
    (Eventually.of_forall (hCore i)) (hPos i) 2
  have hVN (i:Fin 4):variance (ρ i)=η^2/2:=by
    change (∫y:Plane,ρ i y*‖y-center (ρ i)‖^2)=_
    rw [(hMom i).2.2.2.2.2.1]
    change (d⁻¹)^2*variance (μ i)=_
    rw [hVar,Scales.a]
    change (d⁻¹)^2*((d*η)^2/2)=η^2/2
    field_simp [hd.ne']
  have hCoreN (i:Fin 4):∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (ρ i)) η→ρ i y=0:=by
    have hh:=SourceProbabilityMoments.carrier hd (Eventually.of_forall (hCore i))
    have haDiv:Scales.a q L n/d=η:=by
      change (d*η)/d=η
      exact mul_div_cancel_left₀ _ hd.ne'
    simpa only [←(hMom i).2.2.1,haDiv] using hh
  have hcent (i:Fin 4):center (ρ i)=d⁻¹ • (Scales.R L n:Plane)+
      CenteredGeometry.configuration 1 (p.val n) 0 0 0 i:=by
    rw [(hMom i).2.2.1,hCenter]
    change d⁻¹ • ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (p.val n) 0 0 0 i)=_
    rw [smul_add,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hAxes:CenteredChart.axesCLM (fun i=>center (ρ i))=
      FullChartSmooth.inverseTuple ((1,p.val n,0),(0,0)):=by
    apply Prod.ext
    · apply Prod.ext
      · change (center (ρ 0)-center (ρ 1))/2=_
        rw [hcent,hcent,add_sub_add_left_eq_sub]
        exact CenteredGeometry.points_positive_half_separation _ _ _
      · change (center (ρ 2)-center (ρ 3))/2=_
        rw [hcent,hcent,add_sub_add_left_eq_sub]
        exact CenteredGeometry.points_negative_half_separation _ _ _
    · change midpointOffset (center (ρ 0)) (center (ρ 1)) (center (ρ 2)) (center (ρ 3))=0
      rw [hcent,hcent,hcent,hcent]
      simp [midpointOffset,CenteredGeometry.configuration,CenteredGeometry.points];ring
  refine ⟨fun i=>⟨(hMom i).1,(hMom i).2.1,(hMom i).2.2.2.1,(hMom i).2.2.2.2.1,
    hCenter i,(hMom i).2.2.1,hVar i,hVN i,hCore i,hCoreN i⟩,hAxes,?_,?_⟩
  · rw [hAxes]
    have hp:|p.val n|≤1/16:=(p.property n).trans (hb n).le
    refine ⟨((1,p.val n,0),(0,0)),?_,by norm_num,rfl⟩
    refine ⟨by norm_num,?_,by norm_num⟩
    constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2]
  · change (∑i:Fin 4,variance (ρ i))=2*η^2
    simp only [hVN,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    ring

end EulerLean.Patch.TriggeredHierarchyInitialChartC1
