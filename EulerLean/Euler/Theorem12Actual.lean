import EulerLean.Patch.OriginalProposition68
import EulerLean.Euler.FiniteInstabilityWitness
import EulerLean.Euler.BoundedRenormalization

/-! Theorem 1.2 with Definition 1.1 on the closed time interval.
All finite evolutions use one hierarchy scale at q = max(p,3).
The common limiting disk datum and the signed test are shared by the
two solutions after interpolation to the prescribed exponent. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler
open Set MeasureTheory Compactness
open scoped ENNReal

/-- The constructed witnesses also retain their unbounded common datum
and the bounded continuous renormalizations on the same two flows. -/
theorem theorem12_witness (p:ℝ) (hp:1<p) :
    ∃ν:Plane→ℝ,HasCompactSupport ν ∧ MemLp ν 1 volume ∧ MemLp ν (ENNReal.ofReal p) volume ∧
      ¬MemLp ν ⊤ volume ∧ ∃quiet trig:LagrangianEulerEvolution p hp ν,
      Theorem12EvolutionConclusions quiet ∧ Theorem12EvolutionConclusions trig ∧ HasPositiveSignedGap quiet trig ∧
      HasContinuousBoundedRenormalizedTransport quiet.vorticity ν quiet.velocity ∧
      HasContinuousBoundedRenormalizedTransport trig.vorticity ν trig.velocity ∧
      ∃t∈Ioc (0:ℝ) 1,¬trig.vorticity t=ᵐ[volume]quiet.vorticity t :=by
  obtain ⟨L,_,b,hDisks,hCompact,_,_,_,_,_,hFinite⟩:=Patch.OriginalProposition68.exists_instability
    (le_max_right p 3) (hp.trans_le (le_max_left p 3))
  obtain ⟨h₁,hpν,quiet,trig,hQ,hT,hGap⟩:=FiniteInstabilityWitness.prescribed_pair hp hFinite
  have hq:2<max p 3:=(by norm_num : (2:ℝ)<3).trans_le (le_max_right p 3)
  have hνq:=(hFinite.initial_lq .quiet).limit_memLp
  exact ⟨Patch.SignedHierarchyData.datum (max p 3) L b,hCompact,h₁,hpν,hDisks.2.2.2.2.2,
    quiet,trig,hQ,hT,hGap,quiet.continuous_bounded_renormalized_transport hCompact hq hνq,
    trig.continuous_bounded_renormalized_transport hCompact hq hνq,
    FiniteInstabilityWitness.ae_distinct_of_signed_gap hGap⟩

/-- Nonuniqueness with one common compactly supported real vorticity datum
in L¹ ∩ Lᵖ, for every finite real exponent p > 1. -/
theorem theorem12 : Theorem12Target :=by
  intro p hp
  obtain ⟨ν,hc,h₁,hpν,_,quiet,trig,hQ,hT,hGap,_⟩:=theorem12_witness p hp
  exact ⟨ν,hc,h₁,hpν,quiet,trig,hQ,hT,hGap⟩

end EulerLean.Euler
