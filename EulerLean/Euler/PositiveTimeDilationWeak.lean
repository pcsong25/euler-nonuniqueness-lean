import EulerLean.Euler.PositiveTimeDilationMeasure

/-!
# Finite time windows of the unforced Euler equation

The distributional momentum and divergence identities, with local and
tested integrability, persist when a positive fraction of a solution is
observed on the unit interval. The transformed pressure is the square
of the time scale times the original pressure.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PositiveTimeDilationWeak
open Set MeasureTheory WeakEquation PositiveTimeDilationTests PositiveTimeDilationMeasure

theorem localBounds {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (h : LocalEulerIntegrability u P) :
    LocalEulerIntegrability (fun t x => a • u (a * t) x) (fun t x => a ^ 2 * P (a * t) x) := by
  refine ⟨(locallyIntegrable ha ha₁ h.velocity).smul a, ?_,
    (locallyIntegrable ha ha₁ h.pressure).smul (a ^ 2)⟩
  have hsq := (locallyIntegrable ha ha₁ h.velocity_sq).smul (a ^ 2)
  change LocallyIntegrableOn (fun z : ℝ × Plane => a ^ 2 * ‖u (a * z.1) z.2‖ ^ 2)
    spacetimeSlab at hsq
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow] using hsq

theorem weakEuler {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (h : IsWeakEuler u P) :
    IsWeakEuler (fun t x => a • u (a * t) x) (fun t x => a ^ 2 * P (a * t) x) := by
  have hlocal := localBounds ha ha₁ h.1.locallyIntegrable
  constructor
  · refine hasWeakEulerMomentum_iff_local_and_tests.mpr ⟨hlocal, ?_⟩
    intro φ hφ
    simp_rw [momentum ha u P hφ]
    rw [integral_const_mul]
    suffices hzero : (∫ z, momentumDensity u P (pushTest a φ) (timeMap a z) ∂spacetimeVolume) = 0 by
      rw [hzero, mul_zero]
    apply integral_comp_eq_zero ha ha₁ _ (h.1.momentum_eq _ (PositiveTimeDilationTests.interior ha ha₁ hφ))
    intro z hz
    have hout : z ∉ tsupport (pushTest a φ) := fun hin => hz (PositiveTimeDilationTests.support ha hφ hin)
    simp [momentumDensity, timeTestDerivative, spatialTestDerivative, spatialTestDivergence,
      fderiv_of_notMem_tsupport ℝ hout]
  · refine isWeaklyDivergenceFree_iff_local_and_tests.mpr ⟨hlocal.velocity, ?_⟩
    intro ψ hψ
    simp_rw [divergence ha u hψ]
    rw [integral_const_mul]
    suffices hzero : (∫ z, divergenceDensity u (pushTest a ψ) (timeMap a z) ∂spacetimeVolume) = 0 by
      rw [hzero, mul_zero]
    apply integral_comp_eq_zero ha ha₁ _ (h.2.divergence_eq _ (PositiveTimeDilationTests.interior ha ha₁ hψ))
    intro z hz
    exact fderiv_apply_eq_zero_off_tsupport
      (fun hin => hz (PositiveTimeDilationTests.support ha hψ hin)) _

end EulerLean.Euler.PositiveTimeDilationWeak
