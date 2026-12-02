import EulerLean.Euler.ClosedSlabEvolution
import EulerLean.Euler.PreservedMiddleCanonicalHistory
import EulerLean.Euler.BoundedEulerEvolution

/-!
# A genuine unit Euler evolution using the selected larger-history functions

Source Definition1.1/Theorem1.2, p.3. The supplied middle factory remains
fixed. Its genuine pressure is constructed, and all of its unit Euler
and conservation conclusions transfer to the actual shifted larger
vorticity and its pointwise canonical velocity. The negative factory's
actual initial trace supplies the joining equality, not a desired slab
identity. Both original unit flow maps are retained. The suffix function
may be the actual chosen suffix of the proved larger canonical history.
No Euler law outside the unit middle or new physical clock is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PreservedMiddleEulerEvolution
open Set MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

theorem exists_evolution (p : ℝ) (hp : 1<p) {Ω₀ : Plane→ℝ}
    (hΩ₁ : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume) {R RN : ℝ}
    (hsΩ : ∀ x:Plane,x∉Metric.closedBall (0:Plane) R → Ω₀ x=0)
    (hsN : ∀ x:Plane,x∉Metric.closedBall (0:Plane) RN → -Ω₀ x=0)
    {X : ℕ→ℝ→C(Labels R,Plane)} {XN : ℕ→ℝ→C(Labels RN,Plane)}
    (hX : ∀ n,RegularizedEuler.Conclusion Ω₀ hΩ₁ n R (X n))
    (hXN : ∀ n,RegularizedEuler.Conclusion (fun x=>-Ω₀ x) hΩ₁.neg n RN (XN n))
    (Poutside : ℝ→Plane→ℝ) :
    let N:=BoundedEulerTransport.vorticity (fun x=>-Ω₀ x) RN XN
    let M:=BoundedEulerTransport.vorticity Ω₀ R X
    let ω:=fun t=>PreservedMiddleCanonicalHistory.vorticity N M Poutside (1+t)
    ∃ e : LagrangianEulerEvolution p hp Ω₀,
      e.vorticity=ω ∧ e.velocity=(fun t=>canonicalVelocity (ω t)) ∧
      e.flow=BoundedEulerFlow.forward Ω₀ R X ∧ e.inverseFlow=BoundedEulerFlow.inverse Ω₀ R X ∧
      Theorem12EvolutionConclusions e := by
  dsimp only
  let N:=BoundedEulerTransport.vorticity (fun x=>-Ω₀ x) RN XN
  let M:=BoundedEulerTransport.vorticity Ω₀ R X
  let ω:=fun t=>PreservedMiddleCanonicalHistory.vorticity N M Poutside (1+t)
  let u:=fun t=>canonicalVelocity (ω t)
  obtain ⟨P,hP⟩:=JointPressure.exists_joint_pressure_constructed hΩ₁ hΩTop hsΩ hX
  let e:=BoundedEulerEvolution.evolution p hp hΩ₁ hΩTop hsΩ hX hP
  have hNzero : N 0=(fun x=>-Ω₀ x):=
    BoundedEulerTransport.initial_vorticity hΩ₁.neg hΩTop.neg hsN hXN
  have hMzero : M 0=Ω₀:=BoundedEulerTransport.initial_vorticity hΩ₁ hΩTop hsΩ hX
  have hTrace : (fun x=>-N 0 x)=M 0:=by
    funext x
    rw [hNzero,hMzero]
    exact neg_neg _
  have hω (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ω t=e.vorticity t:=
    PreservedMiddleCanonicalHistory.middle_eq hTrace t ht
  have hu (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : u t=e.velocity t:=by
    change canonicalVelocity (ω t)=BoundedEulerFlow.field Ω₀ R X t
    rw [hω t ht]
    exact funext (fun x=>(BoundedEulerTransport.field_eq_canonicalVelocity hΩ₁ hΩTop hsΩ hX t ht x).symm)
  refine ⟨ClosedSlabEvolution.evolution e ω u hω hu,rfl,rfl,rfl,rfl,?_⟩
  exact ClosedSlabEvolution.conclusions e
    (BoundedEulerEvolution.theorem12Conclusions p hp hΩ₁ hΩTop hsΩ hX hP) ω u hω hu

end EulerLean.Euler.PreservedMiddleEulerEvolution
