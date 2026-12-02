import EulerLean.Euler.WeakIntegrability
import EulerLean.Euler.StreamTestDerivatives
import Mathlib.Analysis.Distribution.Distribution

/-!
# Honest distribution-pressure source momentum on the open physical slab

Source: printed Definition1.1/PDF3. A pressure here is a genuine continuous
functional on scalar smooth compact tests, not an arbitrary assigned function.
The regular-pressure theorem recovers exactly the existing function-pressure
interface. General distribution pressure yields all actual solenoidal and
stream tests, but no function-pressure existence or gauge identification is
asserted. No change is made to the original evolution or Main contract.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.DistributionPressureSource
open Set Filter MeasureTheory WeakEquation
open scoped Distributions

/-- The actual open physical spacetime slab. -/
def slab : TopologicalSpace.Opens (ℝ × Plane) :=
  ⟨spacetimeSlab, isOpen_Ioo.prod isOpen_univ⟩

/-- Existing unbundled interior tests and primary bundled tests have the
same smoothness, compact support, and actual open-slab support. -/
def testOfInterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × Plane → F} (hφ : IsInteriorTest φ) : 𝓓(slab, F) :=
  ⟨φ, hφ.smooth, hφ.compactSupport, hφ.support_subset⟩

private theorem interiorOfTest (φ : 𝓓(slab, Plane)) : IsInteriorTest (φ : ℝ × Plane → Plane) :=
  ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩

/-- Actual real spatial divergence, bundled as a scalar compact smooth test. -/
def divergenceTest (φ : 𝓓(slab, Plane)) : 𝓓(slab, ℝ) :=
  TestFunction.postcompCLM Complex.reCLM (TestFunction.lineDerivCLM ℝ (0, 1) φ) +
    TestFunction.postcompCLM Complex.imCLM (TestFunction.lineDerivCLM ℝ (0, Complex.I) φ)

theorem divergenceTest_apply (φ : 𝓓(slab, Plane)) (z : ℝ × Plane) :
    divergenceTest φ z = spatialTestDivergence φ z := by
  change (TestFunction.lineDerivCLM ℝ (0, 1) φ z).re +
    (TestFunction.lineDerivCLM ℝ (0, Complex.I) φ z).im = _
  simp only [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le φ (show (⊤ : ℕ∞) + 1 ≤ ⊤ by simp)]
  rfl

/-- The primary continuous integral functional of a genuinely locally
integrable pressure. The hypothesis prevents the primary API's nonintegrable
zero fallback from representing a pressure. -/
def regularPressure (P : ℝ → Plane → ℝ)
    (_hP : LocallyIntegrableOn (Function.uncurry P) spacetimeSlab) : 𝓓'(slab, ℝ) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ)
    spacetimeVolume (Function.uncurry P)

theorem regularPressure_apply {P : ℝ → Plane → ℝ}
    (hP : LocallyIntegrableOn (Function.uncurry P) spacetimeSlab) (ψ : 𝓓(slab, ℝ)) :
    regularPressure P hP ψ = ∫ z, P z.1 z.2 * ψ z ∂spacetimeVolume := by
  change (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ)
    spacetimeVolume (Function.uncurry P)) ψ = _
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (hP.mono_measure (ν := spacetimeVolume) Measure.restrict_le_self)]
  congr 1
  funext z
  exact mul_comm _ _

/-- Natural unrestricted-pressure convention: the unforced physical momentum
identity with an actual distribution pressure. The two local assumptions
make the kinetic terms honest regular distributions. No pressure regularity
or desired function-pressure momentum estimate is an input. -/
def HasMomentum (u : ℝ → Plane → Plane) (pressureDist : 𝓓'(slab, ℝ)) : Prop :=
  LocalEulerIntegrability u (fun _ _ => 0) ∧
    ∀ φ : 𝓓(slab, Plane),
      (∫ z, momentumDensity u (fun _ _ => 0) φ z ∂spacetimeVolume) +
        pressureDist (divergenceTest φ) = 0

private theorem local_zero_pressure {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (h : LocalEulerIntegrability u P) : LocalEulerIntegrability u (fun _ _ => 0) :=
  ⟨h.velocity, h.velocity_sq, locallyIntegrableOn_zero⟩

private theorem pressure_integrable {P : ℝ → Plane → ℝ}
    (hP : LocallyIntegrableOn (Function.uncurry P) spacetimeSlab) (φ : 𝓓(slab, Plane)) :
    Integrable (fun z => P z.1 z.2 * spatialTestDivergence φ z) spacetimeVolume := by
  have hi := (divergenceTest φ).integrable_bilin (ContinuousLinearMap.mul ℝ ℝ)
    (hP.mono_measure (ν := spacetimeVolume) Measure.restrict_le_self)
  exact hi.congr (Eventually.of_forall fun z => by
    change divergenceTest φ z * P z.1 z.2 = _
    rw [divergenceTest_apply]
    exact mul_comm _ _)

/-- A regular pressure is exactly the pre-existing function-pressure weak
momentum equation. The velocity and pressure are retained literally. -/
theorem regular_iff {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hP : LocallyIntegrableOn (Function.uncurry P) spacetimeSlab) :
    HasMomentum u (regularPressure P hP) ↔ HasWeakEulerMomentum u P := by
  constructor
  · rintro ⟨hl, hm⟩
    have hlocal : LocalEulerIntegrability u P := ⟨hl.velocity, hl.velocity_sq, hP⟩
    apply hasWeakEulerMomentum_iff_local_and_tests.mpr
    refine ⟨hlocal, ?_⟩
    intro φ hφ
    have h := hm (testOfInterior hφ)
    rw [regularPressure_apply] at h
    simp only [divergenceTest_apply] at h
    have hsum : momentumDensity u P φ = fun z =>
        momentumDensity u (fun _ _ => 0) φ z + P z.1 z.2 * spatialTestDivergence φ z := by
      funext z
      simp only [momentumDensity, zero_mul, add_zero]
    have hi : Integrable (fun z => P z.1 z.2 * spatialTestDivergence φ z) spacetimeVolume :=
      pressure_integrable hP (testOfInterior hφ)
    rw [hsum, integral_add (momentumDensity_integrable hl hφ) hi]
    exact h
  · intro h
    refine ⟨local_zero_pressure h.locallyIntegrable, ?_⟩
    intro φ
    have hφ := interiorOfTest φ
    have he := h.momentum_eq φ hφ
    have hsum : momentumDensity u P φ = fun z =>
        momentumDensity u (fun _ _ => 0) φ z + P z.1 z.2 * spatialTestDivergence φ z := by
      funext z
      simp only [momentumDensity, zero_mul, add_zero]
    rw [hsum, integral_add (momentumDensity_integrable (local_zero_pressure h.locallyIntegrable) hφ)
      (pressure_integrable hP φ)] at he
    simpa only [regularPressure_apply, divergenceTest_apply] using he

/-- Every actual solenoidal test eliminates any distribution pressure. Both
integrability and the zero kinetic pairing follow from source momentum. -/
theorem solenoidal_momentum {u : ℝ → Plane → Plane} {pressureDist : 𝓓'(slab, ℝ)}
    (hm : HasMomentum u pressureDist) {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ)
    (hdiv : ∀ z, spatialTestDivergence φ z = 0) :
    Integrable (momentumDensity u (fun _ _ => 0) φ) spacetimeVolume ∧
      (∫ z, momentumDensity u (fun _ _ => 0) φ z ∂spacetimeVolume) = 0 := by
  have hz : divergenceTest (testOfInterior hφ) = 0 := by
    ext z
    exact (divergenceTest_apply _ z).trans (hdiv z)
  have he := hm.2 (testOfInterior hφ)
  rw [hz, map_zero, add_zero] at he
  exact ⟨momentumDensity_integrable hm.1 hφ, he⟩

/-- The genuine spatial stream of every scalar interior test satisfies the
kinetic momentum identity for arbitrary source pressure, with no assumption
on the pressure gauge or reconstruction. -/
theorem stream_momentum {u : ℝ → Plane → Plane} {pressureDist : 𝓓'(slab, ℝ)}
    (hm : HasMomentum u pressureDist) {ψ : ℝ × Plane → ℝ} (hψ : IsInteriorTest ψ) :
    Integrable (momentumDensity u (fun _ _ => 0) (StreamTestDerivatives.streamTest ψ))
        spacetimeVolume ∧
      (∫ z, momentumDensity u (fun _ _ => 0) (StreamTestDerivatives.streamTest ψ) z
        ∂spacetimeVolume) = 0 :=
  solenoidal_momentum hm (StreamTestDerivatives.isInteriorTest_streamTest hψ)
    (StreamTestDerivatives.spatialTestDivergence_streamTest hψ.smooth)

end EulerLean.Euler.DistributionPressureSource
