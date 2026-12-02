import EulerLean.Euler.MollifierApproximation
import EulerLean.Euler.CanonicalMollifiedFlow

/-!
# The actual canonical smooth approximation sequence

The kernels are the fixed normalized bumps from MollifierApproximation.
Every approximate velocity and flow below is constructed from the same
prescribed vorticity representative. Uniform speed and Osgood constants are
inherited, uniform velocity approximation is proved, and actual measure
preservation of the selected smooth two-time maps follows from their proved
identification with the smooth variational flows. No limit-flow measure
preservation or trajectory convergence is asserted here.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalMollifierSequence

open Set Filter MeasureTheory
open scoped ENNReal Topology

def velocitySequence (ω : ℝ → Plane → ℝ) (n : ℕ) : ℝ → Plane → Plane :=
  CanonicalMollifiedFlow.field (MollifierApproximation.mollifier n) ω

def flowSequence (ω : ℝ → Plane → ℝ) (n : ℕ) : ℝ → ℝ → Plane → Plane :=
  Osgood.twoTimeFlow (velocitySequence ω n)

section Vorticity

variable {ω : ℝ → Plane → ℝ} {M : ℝ}
  (h1 : StrongLpPath ω 1 le_rfl volume)
  (h3 : StrongLpPath ω 3 (by norm_num) volume)
  (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume)
  (hM : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)

include h1 h3 hTop hM

omit h3 in
/-- Every approximating field has the same actual global speed bound. -/
theorem norm_velocitySequence_le (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ‖velocitySequence ω n t x‖ ≤ (2 * Real.pi + 1) * M := by
  exact MollifierApproximation.norm_velocity_le
    (fun s hs z => norm_canonicalVelocity_le_uniform_one_top
      (h1.memLp s hs) (hTop s hs) (hM s hs) z) ht n x

/-- The Osgood constant is unchanged by normalized nonnegative convolution,
uniformly in n, for every modulus scale A≥1. -/
theorem osgood_velocitySequence (n : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
    ‖velocitySequence ω n t x - velocitySequence ω n t y‖ ≤
      ((28 * Real.pi + 8) * M) * Osgood.osgoodModulus A ‖x - y‖ := by
  exact MollifierApproximation.osgood_modulus_velocity (v := fun r => canonicalVelocity (ω r))
    (continuousOn_canonicalVelocity_spacetime h1 h3 hTop)
    (fun s hs z w hzw => Osgood.canonicalVelocity_sub_le_osgood
      (h1.memLp s hs) (hTop s hs) (hM s hs) hA z w hzw) ht n x y hxy

omit h3 in
/-- One kernel index gives uniform approximation over all physical times
and the whole plane, from genuine canonical vorticity norms. -/
theorem uniform_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      ‖velocitySequence ω n t x - canonicalVelocity (ω t) x‖ < ε := by
  have hM₀ : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 (by norm_num))
  exact MollifierApproximation.uniform_approximation
    (fun t ht => (continuous_canonicalVelocity_of_memLp_one_top
      (h1.memLp t ht) (hTop t ht)).aestronglyMeasurable)
    (by positivity : 0 ≤ (28 * Real.pi + 8) * M)
    (fun t ht x y hxy => Osgood.canonicalVelocity_sub_le_osgood
      (h1.memLp t ht) (hTop t ht) (hM t ht) le_rfl x y hxy) hε

/-- The same selected smooth two-time maps agree with the actual smooth
variational-flow construction at every physical pair of times. -/
theorem flowSequence_eq_flowOn (n : ℕ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    flowSequence ω n t s x = PDE.Analysis.ODE.flowOn (velocitySequence ω n) 0 1 t s x := by
  have hM₀ : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 (by norm_num))
  let U : ℝ := (2 * Real.pi + 1) * M
  let A : ℝ := max 1 (2 * U)
  let C : ℝ := (28 * Real.pi + 8) * M
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  exact MollifierApproximation.twoTimeFlow_velocity_eq_flowOn
    (v := fun r => canonicalVelocity (ω r)) hU hA hC (le_max_right _ _)
    (continuousOn_canonicalVelocity_spacetime h1 h3 hTop)
    (fun r hr z => norm_canonicalVelocity_le_uniform_one_top
      (h1.memLp r hr) (hTop r hr) (hM r hr) z)
    (fun r hr z w hzw => Osgood.canonicalVelocity_sub_le_osgood
      (h1.memLp r hr) (hTop r hr) (hM r hr) (le_max_left _ _) z w hzw) n hs ht x

/-- Every actual selected smooth approximating map preserves Lebesgue
measure, in either time direction. -/
theorem measurePreserving_flowSequence (n : ℕ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving (flowSequence ω n t s) volume volume := by
  have heq : flowSequence ω n t s = PDE.Analysis.ODE.flowOn (velocitySequence ω n) 0 1 t s :=
    funext (flowSequence_eq_flowOn h1 h3 hTop hM n hs ht)
  rw [heq]
  exact CanonicalMollifiedFlow.measurePreserving_flowOn
    (MollifierApproximation.contDiff_mollifier n) (MollifierApproximation.hasCompactSupport_mollifier n)
    h1 h3 hTop hM ht hs

/-- The explicit smooth forward/reverse approximating flow also satisfies
the actual regular-Lagrangian-flow interface. -/
theorem isInvertibleRegularLagrangianFlow (n : ℕ) :
    Flow.IsInvertibleRegularLagrangianFlow (velocitySequence ω n)
      (SmoothRegularFlow.forward (velocitySequence ω n))
      (SmoothRegularFlow.inverse (velocitySequence ω n)) := by
  exact CanonicalMollifiedFlow.isInvertibleRegularLagrangianFlow
    (MollifierApproximation.contDiff_mollifier n) (MollifierApproximation.hasCompactSupport_mollifier n)
    h1 h3 hTop hM

end Vorticity

end EulerLean.Euler.CanonicalMollifierSequence
