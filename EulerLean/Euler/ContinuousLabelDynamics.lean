import EulerLean.Euler.OsgoodPicard
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Actual complete-Banach dynamics from continuous compact-label velocities

The continuous velocity on the closed physical time interval is extended by
time projection. Its genuine Bochner primitive in C(labels, Plane) has the
actual derivative, including both endpoints. Continuous evaluation commutes
with that integral. Consequently genuine pointwise trajectory integral
equations identify this Banach curve with the actual compact-label flow.
This supplies no assumed Banach differentiability or nonlinear uniqueness.
-/

noncomputable section

namespace EulerLean.Euler.ContinuousLabelDynamics

open Set Filter MeasureTheory
open scoped Topology

variable {A : Type*} [TopologicalSpace A]

/-- The actual compact-label velocity, with its compact-open norm topology. -/
def velocityPath (v : C(Icc (0 : ℝ) 1 × A, Plane)) : C(Icc (0 : ℝ) 1, C(A, Plane)) :=
  v.curry

/-- Constant time extension outside the physical slab, retaining continuity. -/
def extendedVelocity (v : C(Icc (0 : ℝ) 1 × A, Plane)) (t : ℝ) : C(A, Plane) :=
  velocityPath v (projIcc 0 1 zero_le_one t)

theorem continuous_extendedVelocity (v : C(Icc (0 : ℝ) 1 × A, Plane)) :
    Continuous (extendedVelocity v) :=
  (velocityPath v).continuous.comp (continuous_projIcc (h := zero_le_one))

theorem extendedVelocity_of_mem (v : C(Icc (0 : ℝ) 1 × A, Plane))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : A) :
    extendedVelocity v t a = v (⟨t, ht⟩, a) := by
  simp only [extendedVelocity, projIcc_of_mem zero_le_one ht]
  rfl

variable [CompactSpace A]

/-- A genuine complete-Banach integral, never a pointwise integral assigned
an unproved continuity or derivative. -/
def configuration (x₀ : C(A, Plane)) (v : C(Icc (0 : ℝ) 1 × A, Plane))
    (t : ℝ) : C(A, Plane) := x₀ + ∫ s in (0 : ℝ)..t, extendedVelocity v s

@[simp] theorem configuration_initial (x₀ : C(A, Plane))
    (v : C(Icc (0 : ℝ) 1 × A, Plane)) : configuration x₀ v 0 = x₀ := by
  simp [configuration]

theorem hasDerivAt_configuration (x₀ : C(A, Plane))
    (v : C(Icc (0 : ℝ) 1 × A, Plane)) (t : ℝ) :
    HasDerivAt (configuration x₀ v) (extendedVelocity v t) t := by
  have hc := continuous_extendedVelocity v
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x₀

theorem contDiff_configuration (x₀ : C(A, Plane))
    (v : C(Icc (0 : ℝ) 1 × A, Plane)) : ContDiff ℝ 1 (configuration x₀ v) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hasDerivAt_configuration x₀ v t).differentiableAt, ?_⟩
  have heq : deriv (configuration x₀ v) = extendedVelocity v :=
    funext fun t => (hasDerivAt_configuration x₀ v t).deriv
  rw [heq]
  exact continuous_extendedVelocity v

theorem configuration_apply (x₀ : C(A, Plane))
    (v : C(Icc (0 : ℝ) 1 × A, Plane)) (t : ℝ) (a : A) :
    configuration x₀ v t a = x₀ a + ∫ s in (0 : ℝ)..t, extendedVelocity v s a := by
  change x₀ a + (ContinuousMap.evalCLM ℝ a) (∫ s in (0 : ℝ)..t, extendedVelocity v s) = _
  rw [← (ContinuousMap.evalCLM ℝ a).intervalIntegral_comp_comm
    ((continuous_extendedVelocity v).intervalIntegrable 0 t)]
  rfl

/-- Genuine pointwise integral equations give the actual Banach curve at
every label and time. The equations, rather than a derivative oracle, are
the inputs to this calculus bridge. -/
theorem configuration_eq_of_integral_equation (x₀ : C(A, Plane))
    (v : C(Icc (0 : ℝ) 1 × A, Plane)) {F : ℝ → A → Plane}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : A,
      F t a = x₀ a + ∫ s in (0 : ℝ)..t, extendedVelocity v s a) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : A, configuration x₀ v t a = F t a := by
  intro t ht a
  rw [configuration_apply, hF t ht a]

end EulerLean.Euler.ContinuousLabelDynamics
