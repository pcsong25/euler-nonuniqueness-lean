import EulerLean.Patch.QuietHierarchyInitialCarrier
import EulerLean.Vortex.SourceQuietChartClosure

/-!
# Genuine initial moments and source charts of the SAME finite quiet family

Literal transported-disk traces give BOTH actual weighted first and
variance integrabilities before their values and all-four variance sum.
The actual normalized probability centers (not merely formal point labels)
then give the SAME inverse source chart, including zero midpoint offset.
No initial moment, center, chart, core radius or stop certificate is input.
TagData is the existing proved family output, unchanged. Actual normalized
initial moments are derived internally from the true core and current Top.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.QuietHierarchyInitialDataC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

variable {q L B:ℝ} {N:ℕ} {hq:1<q}
  {e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq (initial q L B p)}

theorem moments (he:TagData e) (p:Parameters q L B N) (n:Fin (N+1)):
    let μ:=fun i:Fin 4=>FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i))
    (∀i,Integrable (fun x:Plane=>μ i 0 x • x) volume ∧
      Integrable (fun x:Plane=>μ i 0 x*‖x-center (μ i 0)‖^2) volume ∧
      center (μ i 0)=centers q L B p (n,i) ∧ variance (μ i 0)=(Scales.a q L n)^2/2) ∧
    (∑i:Fin 4,variance (μ i 0))=2*(Scales.a q L n)^2:=by
  dsimp only
  have hEach (i:Fin 4):= ((he p).2.2.2.2 (n,i)).2.1
  have hDisk (i:Fin 4):FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0=
      InitialClusterEnergy.translatedDensity (Scales.a q L n) (centers q L B p (n,i)):=by
    rw [hEach i]
    funext x
    simp only [radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
  have hValues (i:Fin 4):variance (FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0)=
      (Scales.a q L n)^2/2:=by
    rw [hDisk i]
    exact (InitialClusterEnergy.variance_translatedDensity (Scales.a_pos q L n) _).2
  constructor
  · intro i
    rw [hDisk i]
    exact ⟨InitialClusterEnergy.integrable_weighted_translated _ _ continuous_id,
      (InitialClusterEnergy.variance_translatedDensity (Scales.a_pos q L n) _).1,
      InitialClusterEnergy.center_translatedDensity (Scales.a_pos q L n) _,
      (InitialClusterEnergy.variance_translatedDensity (Scales.a_pos q L n) _).2⟩
  · simp only [hValues,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    ring

theorem core_carrier (he:TagData e) (p:Parameters q L B N) (n:Fin (N+1)):
    ∀i:Fin 4,∀x:Plane,x∉Metric.closedBall
      (center (FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0))
      (Scales.a q L n)→
      FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0 x=0:=by
  intro i x hx
  have hc:=((moments he p n).1 i).2.2.1
  rw [hc] at hx
  have hOut:x∉Metric.ball (centers q L B p (n,i)) (Scales.a q L n):=
    fun h=>hx (Metric.ball_subset_closedBall h)
  rw [((he p).2.2.2.2 (n,i)).2.1]
  simpa only [radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using
    InitialClusterEnergy.translatedDensity_zero_of_notMem hOut

theorem normalized_axes (he:TagData e) (p:Parameters q L B N) (n:Fin (N+1)):
    CenteredChart.axesCLM (normalizedCenters e p 0 n)=
      FullChartSmooth.inverseTuple ((1,p.val n,0),(0,0)):=by
  have hcent (i:Fin 4):normalizedCenters e p 0 n i=
      (Scales.d q L n)⁻¹ • (Scales.R L n:Plane)+CenteredGeometry.configuration 1 (p.val n) 0 0 0 i:=by
    have hc:=((moments he p n).1 i).2.2.1
    change (∫x:Plane,FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0 x • x)=
      centers q L B p (n,i) at hc
    rw [normalizedCenters,hc,centers,smul_add,smul_smul,inv_mul_cancel₀ (Scales.d_pos q L n).ne',one_smul]
  apply Prod.ext
  · apply Prod.ext
    · change (normalizedCenters e p 0 n 0-normalizedCenters e p 0 n 1)/2=_
      rw [hcent,hcent,add_sub_add_left_eq_sub]
      exact CenteredGeometry.points_positive_half_separation _ _ _
    · change (normalizedCenters e p 0 n 2-normalizedCenters e p 0 n 3)/2=_
      rw [hcent,hcent,add_sub_add_left_eq_sub]
      exact CenteredGeometry.points_negative_half_separation _ _ _
  · change midpointOffset (normalizedCenters e p 0 n 0)
      (normalizedCenters e p 0 n 1) (normalizedCenters e p 0 n 2) (normalizedCenters e p 0 n 3)=0
    rw [hcent,hcent,hcent,hcent]
    simp [midpointOffset,CenteredGeometry.configuration,CenteredGeometry.points]; ring

theorem actual_initial_chart (he:TagData e)
    (hb:∀n:ℕ,B*Scales.ReferenceBox.width q L n<1/16)
    (p:Parameters q L B N) (n:Fin (N+1)):
    let μ:=fun i:Fin 4=>FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i))
    let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ i 0))
    (∀i,Integrable (fun x:Plane=>μ i 0 x • x) volume ∧
      Integrable (fun x:Plane=>CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ i 0) x • x) volume) ∧
    CenteredChart.axesCLM y=FullChartSmooth.inverseTuple ((1,p.val n,0),(0,0)) ∧
    CenteredChart.axesCLM y∈SourceQuietChartClosure.sourceBox:=by
  dsimp only
  have hMom (i:Fin 4):=SourceProbabilityMoments.centroid (Scales.d_pos q L n)
    ((((he p).2.2.2.2 (n,i)).2.2.2.1 0 ⟨le_rfl,zero_le_one⟩).2.2.1)
    (Eventually.of_forall (core_carrier he p n i))
  have hy (i:Fin 4):center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
      (FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0))=
      normalizedCenters e p 0 n i:= (hMom i).2.2
  have hAxes:=normalized_axes he p n
  have hActual:CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
      (FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0)))=
      FullChartSmooth.inverseTuple ((1,p.val n,0),(0,0)):=by simpa only [hy] using hAxes
  refine ⟨fun i=>⟨(hMom i).1,(hMom i).2.1⟩,hActual,?_⟩
  rw [hActual]
  have hp:|p.val n|≤1/16:=(p.property n).trans (hb n).le
  refine ⟨((1,p.val n,0),(0,0)),?_,by norm_num,rfl⟩
  refine ⟨by norm_num,?_,by norm_num⟩
  constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2]

end EulerLean.Patch.QuietHierarchyInitialDataC1
