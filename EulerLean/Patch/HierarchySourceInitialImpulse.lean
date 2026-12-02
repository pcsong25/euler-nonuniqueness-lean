import EulerLean.Patch.QuietHierarchyInitialDataC1
import EulerLean.Patch.TriggeredHierarchyEulerParameterFamily
import EulerLean.Patch.ClusterEnergy

/-!
# Actual time-zero signed impulse of quiet and triggered source tags

Source PDF43--44 and69, the original initial zero used in (5.5).
Genuine weighted component integrability precedes finite linearity of the
WHOLE physical signed-density integral. Its exact value is Gamma times
the actual centroid signedImpulse, hence twice Gamma times the relative
pair-midpoint offset, not the unweighted arithmetic mean.

Quiet115 supplies actual disk first moments and original centers from
SAME-family TagData. The original macro translation cancels by the true
balanced signs. Triggered171 supplies actual tag time-zero traces, and
its original260 disk_moments/disk_impulse_zero are reused unchanged for
EVERY angle and every prior outgoing state. No MomentData, initial impulse
identity, chosen center or new flow/factory is supplied.

All results retain the literal physical tags, Gamma_n*(+,+,-,-), original
phase and physical time0. There is no reset, assertion of zero impulse at
later times, impulse-growth estimate, or full(5.5)/(5.14) conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceInitialImpulse
open Set Filter MeasureTheory Euler Vortex ConfigurationField CorrectedEnergyStatic
open scoped ENNReal Topology

theorem raw_impulse (Γ:ℝ) (μ:Fin 4→Plane→ℝ)
    (hI:∀i,Integrable (fun x:Plane=>μ i x • x) volume) :
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
    Integrable (fun x:Plane=>ω x • x) volume ∧
    (∫x:Plane,ω x • x)=Γ • signedImpulse (fun i=>center (μ i)) := by
  dsimp only
  have hRows (i:Fin 4):Integrable (fun x:Plane=>(Γ*strength i) • (μ i x • x)) volume :=
    (hI i).smul (Γ*strength i)
  have hPoint (x:Plane):ClusterEnergy.vorticity (fun i=>Γ*strength i) μ x • x=
      ∑i:Fin 4,(Γ*strength i) • (μ i x • x) := by
    simp only [ClusterEnergy.vorticity,Finset.sum_smul,smul_smul]
  refine ⟨(integrable_finsetSum Finset.univ (fun i _=>hRows i)).congr
    (Eventually.of_forall fun x=>(hPoint x).symm),?_⟩
  simp_rw [hPoint]
  rw [integral_finsetSum Finset.univ (fun i _=>hRows i)]
  simp only [integral_smul,mul_smul,←Finset.smul_sum,CorrectedEnergyStatic.center,signedImpulse]

theorem quiet {q L B:ℝ} {N:ℕ} {hq:1<q}
    {e:∀p:QuietHierarchyEulerParameterFamily.Parameters q L B N,
      LagrangianEulerEvolution q hq (QuietHierarchyEulerParameterFamily.initial q L B p)}
    (he:QuietHierarchyEulerParameterFamily.TagData e)
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (n:Fin (N+1)) :
    let μ:=fun i:Fin 4=>FiniteDiskEulerContinuity.tag (e p)
      (QuietHierarchyEulerParameterFamily.radii q L (n,i))
      (QuietHierarchyEulerParameterFamily.centers q L B p (n,i)) 0
    let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L n*strength i) μ
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume) ∧
    Integrable (fun x:Plane=>ω x • x) volume ∧ (∫x:Plane,ω x • x)=0 := by
  dsimp only
  let μ:=fun i:Fin 4=>FiniteDiskEulerContinuity.tag (e p)
    (QuietHierarchyEulerParameterFamily.radii q L (n,i))
    (QuietHierarchyEulerParameterFamily.centers q L B p (n,i)) 0
  have hMom:=QuietHierarchyInitialDataC1.moments he p n
  have hI (i:Fin 4):Integrable (fun x:Plane=>μ i x • x) volume := (hMom.1 i).1
  have hData:=raw_impulse (Scales.Gamma q L n) μ hI
  have hCenter (i:Fin 4):center (μ i)=QuietHierarchyEulerParameterFamily.centers q L B p (n,i) :=
    (hMom.1 i).2.2.1
  have hZero : signedImpulse (fun i=>center (μ i))=0 := by
    simp_rw [hCenter]
    change signedImpulse (fun i=>(Scales.R L n:Plane)+Scales.d q L n •
      CenteredGeometry.configuration 1 (p.val n) 0 0 0 i)=0
    rw [SignedMoment.signedImpulse_translate]
    simp only [signedImpulse,smul_comm (strength _) (Scales.d q L n),←Finset.smul_sum]
    have hz : signedImpulse (CenteredGeometry.configuration 1 (p.val n) 0 0 0)=0 := by
      simp [signedImpulse_eq,CenteredGeometry.configuration,CenteredGeometry.points]
    change Scales.d q L n • signedImpulse (CenteredGeometry.configuration 1 (p.val n) 0 0 0)=0
    rw [hz,smul_zero]
  exact ⟨hI,hData.1,by rw [hData.2,hZero,smul_zero]⟩

theorem triggered {q L B:ℝ} {N:ℕ} {hq:1<q}
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ) (n:Fin (N+1)) :
    let μ:=fun i:Fin 4=>TriggeredHierarchyEulerParameterFamily.tag p v e ψ (n,i) 0
    let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L n*strength i) μ
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume) ∧
    Integrable (fun x:Plane=>ω x • x) volume ∧ (∫x:Plane,ω x • x)=0 := by
  dsimp only
  let μ:=fun i:Fin 4=>TriggeredHierarchyEulerParameterFamily.tag p v e ψ (n,i) 0
  have hTrace (i:Fin 4):μ i=TriggeredHierarchyInitialData.initialTag q L B p v ψ (n,i) :=
    ((he ψ).2.2.2.2 (n,i)).2.1
  have hI (i:Fin 4):Integrable (fun x:Plane=>μ i x • x) volume := by
    rw [hTrace i]
    exact (TriggeredHierarchyInitialData.disk_moments p v ψ (n,i)).1
  have hData:=raw_impulse (Scales.Gamma q L n) μ hI
  have hZero : Scales.Gamma q L n • signedImpulse (fun i=>center (μ i))=0 := by
    have hh:=TriggeredHierarchyInitialData.disk_impulse_zero p v ψ n
    simpa only [hTrace,CorrectedEnergyStatic.center,signedImpulse,mul_smul,←Finset.smul_sum] using hh
  exact ⟨hI,hData.1,hData.2.trans hZero⟩

end EulerLean.Patch.HierarchySourceInitialImpulse
