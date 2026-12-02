import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Whole-plane unforced Euler equations in distributions

Source: Definition 1.1 and Theorem 1.2, p. 3; Section 6.1, pp. 64–65,
arXiv:2610.40553v1. The real plane is represented by `ℂ`; all derivatives and inner
products below are over `ℝ`.

The test fields have compact support inside `(0,1) × ℂ`. The momentum identity is
the distributional equation `∂ₜu + div(u ⊗ u) + ∇P = 0`, with no forcing term.
Local integrability and integrability of tested densities are explicit, so a
nonintegrable density cannot satisfy the equation by totalization of the integral.
No global spatial `L²` requirement is imposed.
`WeakIntegrability.lean` proves that compact smooth tests and the local hypotheses
already imply tested-density integrability, so these explicit fields are redundant.

This is only the distributional-equation ingredient of Definition 1.1. It does not
assert existence, an initial trace, canonical Biot–Savart velocity, exact transport,
or strong continuity in any Lebesgue space.
-/

namespace EulerLean.WeakEquation

open MeasureTheory Set

/-- The open physical spacetime slab. -/
def spacetimeSlab : Set (ℝ × ℂ) := Ioo (0 : ℝ) 1 ×ˢ univ

/-- Lebesgue spacetime measure restricted to the open physical slab. -/
noncomputable def spacetimeVolume : Measure (ℝ × ℂ) :=
  (volume : Measure (ℝ × ℂ)).restrict spacetimeSlab

/-- A smooth test with compact topological support strictly inside the time slab. -/
structure IsInteriorTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ × ℂ → F) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compactSupport : HasCompactSupport φ
  support_subset : tsupport φ ⊆ spacetimeSlab

/-- The time derivative of a spacetime test field. -/
noncomputable def timeTestDerivative (φ : ℝ × ℂ → ℂ) (z : ℝ × ℂ) : ℂ :=
  fderiv ℝ φ z (1, 0)

/-- The spatial derivative of a test field in a specified real planar direction. -/
noncomputable def spatialTestDerivative (φ : ℝ × ℂ → ℂ) (z : ℝ × ℂ) (v : ℂ) : ℂ :=
  fderiv ℝ φ z (0, v)

/-- Real spatial divergence: `∂₁(Re φ) + ∂₂(Im φ)`. -/
noncomputable def spatialTestDivergence (φ : ℝ × ℂ → ℂ) (z : ℝ × ℂ) : ℝ :=
  (spatialTestDerivative φ z 1).re + (spatialTestDerivative φ z Complex.I).im

/-- The real weak-momentum density, including the quadratic convection and pressure terms. -/
noncomputable def momentumDensity (u : ℝ → ℂ → ℂ) (P : ℝ → ℂ → ℝ)
    (φ : ℝ × ℂ → ℂ) (z : ℝ × ℂ) : ℝ :=
  inner ℝ (u z.1 z.2) (timeTestDerivative φ z) +
    inner ℝ (u z.1 z.2) (spatialTestDerivative φ z (u z.1 z.2)) +
    P z.1 z.2 * spatialTestDivergence φ z

/-- The density `u · ∇ₓψ` testing spatial distributional incompressibility. -/
noncomputable def divergenceDensity (u : ℝ → ℂ → ℂ)
    (ψ : ℝ × ℂ → ℝ) (z : ℝ × ℂ) : ℝ :=
  fderiv ℝ ψ z (0, u z.1 z.2)

/-- Local integrability needed to interpret the Euler momentum distributions.

The conditions are local on the open slab with respect to ambient Lebesgue measure;
they impose no integrability near the temporal endpoints or at spatial infinity.
-/
structure LocalEulerIntegrability (u : ℝ → ℂ → ℂ) (P : ℝ → ℂ → ℝ) : Prop where
  velocity : LocallyIntegrableOn (fun z : ℝ × ℂ ↦ u z.1 z.2) spacetimeSlab
  velocity_sq : LocallyIntegrableOn (fun z : ℝ × ℂ ↦ ‖u z.1 z.2‖ ^ 2) spacetimeSlab
  pressure : LocallyIntegrableOn (fun z : ℝ × ℂ ↦ P z.1 z.2) spacetimeSlab

/-- The unforced Euler momentum equation against every real smooth compactly supported
vector test field in `(0,1) × ℂ`.

The tested-integrability field makes the Bochner-integral identity explicitly non-totalized.
It is a well-formedness requirement for the displayed weak equation, not an existence claim.
-/
structure HasWeakEulerMomentum (u : ℝ → ℂ → ℂ) (P : ℝ → ℂ → ℝ) : Prop where
  locallyIntegrable : LocalEulerIntegrability u P
  tested_integrable : ∀ φ : ℝ × ℂ → ℂ, IsInteriorTest φ →
    Integrable (momentumDensity u P φ) spacetimeVolume
  momentum_eq : ∀ φ : ℝ × ℂ → ℂ, IsInteriorTest φ →
    (∫ z, momentumDensity u P φ z ∂spacetimeVolume) = 0

/-- Spatial incompressibility in distributions on the open spacetime slab. -/
structure IsWeaklyDivergenceFree (u : ℝ → ℂ → ℂ) : Prop where
  locallyIntegrable : LocallyIntegrableOn (fun z : ℝ × ℂ ↦ u z.1 z.2) spacetimeSlab
  tested_integrable : ∀ ψ : ℝ × ℂ → ℝ, IsInteriorTest ψ →
    Integrable (divergenceDensity u ψ) spacetimeVolume
  divergence_eq : ∀ ψ : ℝ × ℂ → ℝ, IsInteriorTest ψ →
    (∫ z, divergenceDensity u ψ z ∂spacetimeVolume) = 0

/-- Both distributional equations of whole-plane unforced Euler, with explicit pressure. -/
def IsWeakEuler (u : ℝ → ℂ → ℂ) (P : ℝ → ℂ → ℝ) : Prop :=
  HasWeakEulerMomentum u P ∧ IsWeaklyDivergenceFree u

/-- A spatial test derivative is the real-coordinate directional derivative.

This identifies the direction used in `momentumDensity` with the two usual spatial
derivatives, without differentiating `u` or treating the test as complex-holomorphic.
-/
theorem spatialTestDerivative_eq_coordinates (φ : ℝ × ℂ → ℂ) (z : ℝ × ℂ) (v : ℂ) :
    spatialTestDerivative φ z v =
      v.re • spatialTestDerivative φ z 1 +
        v.im • spatialTestDerivative φ z Complex.I := by
  have hv : (0, v) =
      v.re • ((0, 1) : ℝ × ℂ) + v.im • ((0, Complex.I) : ℝ × ℂ) := by
    ext <;> simp [Complex.real_smul]
  unfold spatialTestDerivative
  rw [hv, map_add, map_smul, map_smul]

/-- The convection pairing is precisely the sum `uᵢuⱼ ∂ⱼφᵢ` in real coordinates. -/
theorem convection_eq_coordinates (φ : ℝ × ℂ → ℂ) (z : ℝ × ℂ) (v : ℂ) :
    inner ℝ v (spatialTestDerivative φ z v) =
      v.re * inner ℝ v (spatialTestDerivative φ z 1) +
        v.im * inner ℝ v (spatialTestDerivative φ z Complex.I) := by
  rw [spatialTestDerivative_eq_coordinates, inner_add_right,
    inner_smul_right, inner_smul_right]

end EulerLean.WeakEquation
