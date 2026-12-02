import EulerLean.Euler.Theorem12Actual

/-! Check the existential statement, its defining predicates and the
transitive axiom closure of the proved theorem. -/
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option format.width 160
open MeasureTheory
open scoped ENNReal

#print EulerLean.Euler.Theorem12Target
#print EulerLean.Euler.LagrangianEulerEvolution
#print EulerLean.Euler.Theorem12EvolutionConclusions
#print EulerLean.Euler.HasPositiveSignedGap
#check @EulerLean.Euler.theorem12
#print EulerLean.Euler.theorem12
#print axioms EulerLean.Euler.theorem12

example : ∀ p : ℝ, ∀ hp : 1 < p, ∃ ω₀ : ℂ → ℝ,
    HasCompactSupport ω₀ ∧ MemLp ω₀ 1 volume ∧ MemLp ω₀ (ENNReal.ofReal p) volume ∧
    ∃ quiet trig : EulerLean.Euler.LagrangianEulerEvolution p hp ω₀,
      EulerLean.Euler.Theorem12EvolutionConclusions quiet ∧
      EulerLean.Euler.Theorem12EvolutionConclusions trig ∧
      EulerLean.Euler.HasPositiveSignedGap quiet trig :=
  EulerLean.Euler.theorem12
