import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Vortex.SourceRigidResidual

/-!
# Actual rotated top disks and moments at physical time zero

Printed21,23,69. The GIVEN original triggered family has its literal top
disk trace for EVERY real angle. Genuine original first and square rows
precede normalized moment/center identities and actual centered carriers.
No quiet top chart, size bound, future tag equality, orbit or phase is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopInitialDataC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic ConfigurationField
open QuietHierarchyEulerParameterFamily (Parameters radii)
open scoped ENNReal Topology

theorem top_disk {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ) (i:Fin 4) :
    TriggeredHierarchyFiniteTagDataC1.tag p v e ψ N i 0=
      InitialClusterEnergy.translatedDensity (Scales.a q L N)
        ((Scales.R L N:Plane)+Scales.d q L N • rotation (Circle.exp ψ) (centralState v.1 v.2 i)) := by
  have hTrace:=((he ψ).2.2.2.2 (⟨N,Nat.lt_succ_of_le (Nat.le_refl N)⟩,i)).2.1
  funext x
  simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos (Nat.le_refl N),
    TriggeredHierarchyInitialData.initialTag,TriggeredHierarchyInitialData.centers,Fin.val_last,
    if_pos rfl,ite_true,radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using
    congrFun hTrace x

theorem properties {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ) :
    let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p v e ψ N i 0
    let d:=Scales.d q L N
    let η:=Scales.eta q L N
    let ρ:=fun i=>CanonicalSpatialRescaling.density d 1 (μ i)
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun y:Plane=>ρ i y • y) volume ∧
      Integrable (fun x:Plane=>μ i x*‖x-center (μ i)‖^2) volume ∧
      Integrable (fun y:Plane=>ρ i y*‖y-center (ρ i)‖^2) volume ∧
      center (μ i)=(Scales.R L N:Plane)+d • rotation (Circle.exp ψ) (centralState v.1 v.2 i) ∧
      center (ρ i)=d⁻¹ •(Scales.R L N:Plane)+rotation (Circle.exp ψ) (centralState v.1 v.2 i) ∧
      variance (μ i)=(Scales.a q L N)^2/2 ∧ variance (ρ i)=η^2/2 ∧
      (∀x:Plane,x∉Metric.closedBall (center (μ i)) (Scales.a q L N)→μ i x=0) ∧
      (∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (ρ i)) η→ρ i y=0)) ∧
    SourceRigidResidual.mean (fun i=>center (μ i))=(Scales.R L N:Plane) ∧
    SourceRigidResidual.mean (fun i=>center (ρ i))=d⁻¹ •(Scales.R L N:Plane) ∧
    (fun i=>center (ρ i)-SourceRigidResidual.mean (fun j=>center (ρ j)))=
      fun i=>rotation (Circle.exp ψ) (centralState v.1 v.2 i) := by
  dsimp only
  let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p v e ψ N i 0
  let d:=Scales.d q L N
  let η:=Scales.eta q L N
  let ρ:=fun i=>CanonicalSpatialRescaling.density d 1 (μ i)
  let b:=fun i=>(Scales.R L N:Plane)+d • rotation (Circle.exp ψ) (centralState v.1 v.2 i)
  have hd:0<d:=Scales.d_pos q L N
  have ha:0<Scales.a q L N:=Scales.a_pos q L N
  have hOriginal:=TriggeredHierarchyFiniteTagDataC1.initial_impulse p v he ψ N (Nat.le_refl N)
  have hFirst (i:Fin 4):Integrable (fun x:Plane=>μ i x • x) volume:=(hOriginal.1 i)
  have hDisk (i:Fin 4):μ i=InitialClusterEnergy.translatedDensity (Scales.a q L N) (b i):=
    top_disk p v he ψ i
  have hCenter (i:Fin 4):center (μ i)=b i:=by
    rw [hDisk i];exact InitialClusterEnergy.center_translatedDensity ha _
  have hVarData (i:Fin 4):Integrable (fun x:Plane=>μ i x*‖x-center (μ i)‖^2) volume ∧
      variance (μ i)=(Scales.a q L N)^2/2:=by
    rw [hDisk i];exact InitialClusterEnergy.variance_translatedDensity ha _
  have hFirstN (i:Fin 4):=SpatialDensityMoments.first_moment hd (hFirst i)
  have hSquareN (i:Fin 4):=SpatialDensityMoments.centered_moment hd (hFirst i) 2 (hVarData i).1
  have hCenterN (i:Fin 4):center (ρ i)=d⁻¹ •(Scales.R L N:Plane)+
      rotation (Circle.exp ψ) (centralState v.1 v.2 i):=by
    rw [(hFirstN i).2,hCenter]
    change d⁻¹ •((Scales.R L N:Plane)+d • rotation (Circle.exp ψ) (centralState v.1 v.2 i))=_
    rw [smul_add,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hVN (i:Fin 4):variance (ρ i)=η^2/2:=by
    change (∫y:Plane,ρ i y*‖y-center (ρ i)‖^2)=_
    rw [(hSquareN i).2]
    change (d⁻¹)^2*variance (μ i)=_
    rw [(hVarData i).2,Scales.a]
    change (d⁻¹)^2*((d*η)^2/2)=η^2/2
    field_simp [hd.ne']
  have hCore (i:Fin 4) (x:Plane) (hx:x∉Metric.closedBall (center (μ i)) (Scales.a q L N)):
      μ i x=0:=by
    rw [hCenter i] at hx
    rw [hDisk i]
    exact InitialClusterEnergy.translatedDensity_zero_of_notMem (fun hi=>hx (Metric.ball_subset_closedBall hi))
  have hCoreN (i:Fin 4):∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (ρ i)) η→ρ i y=0:=by
    have hh:=SourceProbabilityMoments.carrier hd (Eventually.of_forall (hCore i))
    have haDiv:Scales.a q L N/d=η:=by
      change (d*η)/d=η
      exact mul_div_cancel_left₀ _ hd.ne'
    simpa only [←(hFirstN i).2,haDiv] using hh
  have hMeanP:SourceRigidResidual.mean (fun i=>center (μ i))=(Scales.R L N:Plane):=by
    simp only [SourceRigidResidual.mean,Vortex.centroid,hCenter,b,
      centralState_zero,centralState_one,centralState_two,centralState_three,map_neg,smul_neg]
    ring
  have hMeanN:SourceRigidResidual.mean (fun i=>center (ρ i))=d⁻¹ •(Scales.R L N:Plane):=by
    simp only [SourceRigidResidual.mean,Vortex.centroid,hCenterN,
      centralState_zero,centralState_one,centralState_two,centralState_three,map_neg]
    ring
  refine ⟨fun i=>⟨hFirst i,(hFirstN i).1,(hVarData i).1,(hSquareN i).1,
    hCenter i,hCenterN i,(hVarData i).2,hVN i,hCore i,hCoreN i⟩,hMeanP,hMeanN,?_⟩
  funext i
  rw [hMeanN,hCenterN]
  exact add_sub_cancel_left _ _

end EulerLean.Patch.TriggeredHierarchyTopInitialDataC1
