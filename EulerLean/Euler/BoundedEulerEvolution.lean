import EulerLean.Euler.BoundedEulerMomentum

/-!
# Actual bounded-data Lagrangian Euler evolutions

Source: Definition 1.1 and the individual-evolution conclusions of
Theorem 1.2, manuscript page 3. The actual regularized family and one genuine
joint pressure determine the same vorticity, canonical velocity, forward
flow and inverse in every field of the existing evolution predicates.
Actual full unforced momentum is supplied by the proved bounded canonical
momentum theorem, rather than a PDE hypothesis in the final construction.

Every real finite exponent p > 1 is allowed, including p < 3: the literal
transported representative already has strong paths at every finite Banach
exponent. This constructs one bounded-data evolution and its conservation
and transport conclusions; it asserts no nonuniqueness or signed gap.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerEvolution

open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

/-- The same actual constructed representatives form a full Lagrangian
Euler evolution for any prescribed finite real p > 1. All momentum and
incompressibility assertions are proved dependencies of this construction. -/
def evolution (p : ℝ) (hp : 1 < p) {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ}
    (hP : BoundedEulerTimeAverages.JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P) :
    LagrangianEulerEvolution p hp w₀ where
  vorticity := BoundedEulerTransport.vorticity w₀ R X
  velocity := BoundedEulerFlow.field w₀ R X
  pressure := P
  flow := BoundedEulerFlow.forward w₀ R X
  inverseFlow := BoundedEulerFlow.inverse w₀ R X
  vorticity_measurable := BoundedEulerTransport.vorticity_measurable h1 hTop hsupport hX
  velocity_measurable := BoundedEulerTransport.velocity_measurable h1 hTop hsupport hX
  vorticity_l1 := BoundedEulerTransport.strongLp h1 hTop hsupport hX 1 le_rfl (by simp)
  vorticity_lp := BoundedEulerTransport.strongLp h1 hTop hsupport hX
    (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) ENNReal.ofReal_ne_top
  canonical := BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX
  regularLagrangianFlow := (BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow
  exactTransport := BoundedEulerTransport.exactTransport h1 hTop hsupport hX
  initialVorticity := by
    rw [BoundedEulerTransport.initial_vorticity h1 hTop hsupport hX]
  weakEuler := BoundedEulerMomentum.weakEuler h1 hTop hsupport hX hP

/-- Every additional individual-evolution assertion of Theorem 1.2 holds
for this same literal vorticity, velocity and flow, including all initially
finite norms and every initially absolutely integrable Casimir. -/
theorem theorem12Conclusions (p : ℝ) (hp : 1 < p) {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ}
    (hP : BoundedEulerTimeAverages.JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P) :
    Theorem12EvolutionConclusions (evolution p hp h1 hTop hsupport hX hP) := by
  obtain ⟨hw, hr⟩ := BoundedEulerWeakTransport.weak_and_renormalized_transport h1 hTop hsupport hX
  refine ⟨BoundedEulerTransport.strongLocalL2Path_field h1 hTop hsupport hX, hw, hr, ?_, ?_⟩
  · intro r _ _ t ht
    exact BoundedEulerTransport.norms h1 hTop hsupport hX r t ht
  · intro B hB t ht
    exact BoundedEulerWeakTransport.casimirs h1 hTop hsupport hX B hB t ht

/-- Bounded compact initial data alone construct a genuine evolution and
all the existing individual-evolution conclusions of Theorem 1.2. No flow,
pressure, canonical identification, strong path or PDE is assumed here. -/
theorem exists_evolution (p : ℝ) (hp : 1 < p) {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ e : LagrangianEulerEvolution p hp w₀, Theorem12EvolutionConclusions e := by
  obtain ⟨R, _, hsupport, X, hX, _⟩ := BoundedEulerFlow.exists_limit_regularFlow h1 hTop hc
  obtain ⟨P, hP⟩ := JointPressure.exists_joint_pressure_constructed h1 hTop hsupport hX
  exact ⟨evolution p hp h1 hTop hsupport hX hP,
    theorem12Conclusions p hp h1 hTop hsupport hX hP⟩

end EulerLean.Euler.BoundedEulerEvolution
