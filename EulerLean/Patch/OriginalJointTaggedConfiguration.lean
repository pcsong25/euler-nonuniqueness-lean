import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
import EulerLean.Patch.CanonicalQuietStopMonitorsC1

/-! The normalized tagged centroid configuration varies continuously with
the single initial rotation and the original physical time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalJointTaggedConfiguration
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem continuous_centers {q L B : ℝ} {N : ℕ} {hq₀ : 1<q} (hq : 3≤q)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (k : Fin (N+1)) :
    Continuous (fun z : ℝ × Icc (0:ℝ) 1 => fun i : Fin 4 =>
      center (density (d q L k) 1 (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1 k i z.2))) := by
  let μT := fun ψ=>TriggeredHierarchyFiniteTagDataC1.tag p (v) e ψ
  let yT := fun (z:ℝ×Icc (0:ℝ) 1) (i:Fin 4)=>
    (d q L k)⁻¹ • ∫x:Plane,TriggeredHierarchyEulerParameterFamily.tag p (v) e z.1 (k,i) z.2 x •x
  have hk : (k:ℕ)≤N := Nat.le_of_lt_succ k.isLt
  have hYT : Continuous yT := by
    apply continuous_pi
    intro i
    simpa only [yT,Pi.smul_apply] using!
      (TriggeredHierarchyEulerParameterFamily.continuous_tag_moments (p:=p) (v:=v) hq e (k,i)
        (show Continuous (fun x:Plane=>x) from continuous_id)).const_smul ((d q L k)⁻¹)
  have hNorm (ψ:ℝ) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):
      center (CanonicalSpatialRescaling.density (d q L k) 1 (μT ψ k i t))=
        yT (ψ,⟨t,ht⟩) i := by
    obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩ :=
      TriggeredHierarchyFiniteTagDataC1.properties p (v) hTag ψ
    have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hF hΩ h1 hTop
      (μT ψ k) (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (v) ψ k) (hTr k)
      (fun i=>(hP k hk i).1) (fun i=>(hP k hk i).2.1) (fun i=>(hP k hk i).2.2.1)
      (fun i=>(hP k hk i).2.2.2.1) (fun i=>(hP k hk i).2.2.2.2.1)
      (fun i=>(hP k hk i).2.2.2.2.2) (R L k:Plane)
    have hm := hReg.2.2.2.2.2.2.2.2.1 t ht i
    simpa only [μT,yT,ClusterCorrectedTransport.centers,TransportMoment.centroid,
      TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hk,CorrectedEnergyStatic.center] using! hm.2.2
  exact hYT.congr (fun z=>funext fun i=>(hNorm z.1 z.2 z.2.2 i).symm)

end EulerLean.Patch.OriginalJointTaggedConfiguration
