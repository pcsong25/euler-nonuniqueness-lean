import EulerLean.Euler.BoundedEulerEvolution
import EulerLean.Euler.BoundedEulerClassUniqueness

/-!
# Actual constructed models for arbitrary bounded Euler evolutions

Source PDF63-67, the finite evolutions in Proposition6.1. The index type may
contain BOTH source branches and every finite cutoff. One provided common
support ball is fixed BEFORE the actual regularized families and pressures
are selected. The SAME initial representative is used in each model.

Genuine compact support is derived from the actual topological support bound.
The actual kernel/configuration construction supplies all regularized data;
the proved joint pressure constructor supplies a genuine pressure. The actual
bounded-data class uniqueness theorem then identifies ORIGINAL vorticities
and velocities at EVERY physical time, forwards on ONE common label set
before ALL times, and inverses separately at EVERY time. Pressure equality is
not asserted: the constructed canonical pressure is an actual output.
No flow, model equality, strong path, derivative or compactness conclusion is
supplied as an oracle. The original evolution/data/maps remain unchanged.
-/

noncomputable section
namespace EulerLean.Euler.BoundedEvolutionFactory
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem exists_family {ι:Type*} {p:ℝ} {hp:1<p} {w₀:ι→Plane→ℝ}
    (e:∀i,LagrangianEulerEvolution p hp (w₀ i))
    (h1:∀i,MemLp (w₀ i) 1 volume) (hTop:∀i,MemLp (w₀ i) ⊤ volume)
    {R:ℝ} (hsupport:∀i,tsupport (w₀ i)⊆Metric.closedBall (0:Plane) R) :
    ∃ X:ι→ℕ→ℝ→C(CompactLabelTransport.Labels R,Plane),
      (∀i k,RegularizedEuler.Conclusion (w₀ i) (h1 i) k R (X i k)) ∧
      ∃ P:ι→ℝ→Plane→ℝ,
        (∀i,BoundedEulerTimeAverages.JointPoissonPressure (BoundedEulerFlow.field (w₀ i) R (X i)) (P i)) ∧
        (∀i t,t∈Icc (0:ℝ) 1 →
          (e i).vorticity t=ᵐ[volume]BoundedEulerTransport.vorticity (w₀ i) R (X i) t) ∧
        (∀i t,t∈Icc (0:ℝ) 1 →
          (e i).velocity t=ᵐ[volume]BoundedEulerFlow.field (w₀ i) R (X i) t) ∧
        (∀i,∀ᵐ x ∂volume,∀t∈Icc (0:ℝ) 1,
          (e i).flow t x=BoundedEulerFlow.forward (w₀ i) R (X i) t x) ∧
        ∀i t,t∈Icc (0:ℝ) 1 →
          (e i).inverseFlow t=ᵐ[volume]BoundedEulerFlow.inverse (w₀ i) R (X i) t := by
  have hs (i:ι) (x:Plane) (hx:x∉Metric.closedBall (0:Plane) R):w₀ i x=0:=
    image_eq_zero_of_notMem_tsupport (fun hm↦hx (hsupport i hm))
  have hc (i:ι):HasCompactSupport (w₀ i):=
    (isCompact_closedBall (0:Plane) R).of_isClosed_subset (isClosed_tsupport _) (hsupport i)
  choose X hX using fun i k↦RegularizedEuler.exists_on_label_ball (h1 i) (hTop i) (hs i) k
  choose P hP using fun i↦JointPressure.exists_joint_pressure_constructed (h1 i) (hTop i) (hs i) (hX i)
  have he (i:ι):=
    BoundedEulerClassUniqueness.uniqueness (e i)
      (BoundedEulerEvolution.evolution p hp (h1 i) (hTop i) (hs i) (hX i) (hP i))
      (h1 i) (hTop i) (hc i)
  exact ⟨X,hX,P,hP,fun i↦(he i).1,fun i↦(he i).2.1,fun i↦(he i).2.2.1,fun i↦(he i).2.2.2⟩

end EulerLean.Euler.BoundedEvolutionFactory
