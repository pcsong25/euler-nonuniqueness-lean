import EulerLean.Euler.CanonicalContinuity
import EulerLean.Euler.FlowWeakTransport

/-!
# Derived conclusions of an existing canonical Lagrangian Euler evolution

Source: Theorem1.2 and Lemma6.5, PDF pp.3,66–67.
For a genuinely constructed evolution with the source's stronger realq>2
vorticity continuity, all additional evolution conclusions in the main target
follow from the actual flow, transport and canonical representatives. This
constructs no evolution, common datum, second branch or signed observable gap.
-/

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal

/-- The source construction's strong Lq path supplies all additional target
conclusions; the evolution's prescribed exponent remains arbitrary realp>1. -/
theorem LagrangianEulerEvolution.theorem12Conclusions_of_strongLq
    {p : ℝ} {hp : 1 < p} {ω₀ : Plane → ℝ} (e : LagrangianEulerEvolution p hp ω₀)
    {q : ℝ} (hq : 2 < q)
    (hqq : StrongLpPath e.vorticity (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (by linarith : 1 < q)) volume) :
    Theorem12EvolutionConclusions e := by
  have hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume :=
    (memLp_congr_ae e.initialVorticity).mp (hqq.memLp 0 ⟨le_rfl, zero_le_one⟩)
  have hω₀1 : MemLp ω₀ 1 volume :=
    (memLp_congr_ae e.initialVorticity).mp (e.vorticity_l1.memLp 0 ⟨le_rfl, zero_le_one⟩)
  have htransport := e.weak_and_renormalized_transport hq hω₀q
  refine ⟨strongLocalL2Path_of_isCanonicalVelocity hq e.vorticity_l1 hqq e.canonical,
    htransport.1, htransport.2, ?_, ?_⟩
  · intro r _ _
    exact Invariants.eLpNorm_at_every_time e.regularLagrangianFlow e.exactTransport
      hω₀1.aestronglyMeasurable r
  · intro B hB
    exact Invariants.casimirs_at_every_time e.regularLagrangianFlow e.exactTransport B hB

end EulerLean.Euler
