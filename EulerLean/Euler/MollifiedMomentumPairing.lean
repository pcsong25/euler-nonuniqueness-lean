import EulerLean.Euler.TensorTestIntegration
import EulerLean.Euler.ResidualTensorPairing

/-!
# Recovering every weak momentum test from actual smoothed residuals

The two actual coordinate time profiles of one interior vector test are
smooth and compactly supported inside the physical interval. The proved
center residual identity gives their genuine tested integrals. Absolute
triple integrability from local Euler integrability permits integrating
over the spatial center and reconstructing the actual spatially mollified
test. The proved common-support first-derivative approximation then gives
the original test's momentum equation. Residual vanishing is an explicit
intermediate input, discharged by the separate actual div-curl argument;
no mollified PDE, Fubini identity or tensor-density hypothesis is assumed.
-/

noncomputable section

namespace EulerLean.Euler.MollifiedMomentumPairing

open Set Filter MeasureTheory WeakEquation CompactLabelTransport BoundedEulerTimeAverages
open TensorTestIntegration
open scoped Topology

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
  {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
  (hzero : ∀ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h → HasCompactSupport h →
    tsupport h ⊆ Ioo (0 : ℝ) 1 → ∀ ρ : Plane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
        SmoothedTimeMomentum.residual (BoundedEulerFlow.field w₀ R X) P h ρ = 0)

include h1 hTop hsupport hX hP hzero

/-- The coordinate profiles at each actual center are tested using the
proved residual identity; all two tested integrabilities are available. -/
theorem center_momentum_eq_zero {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    (∫ p, centerDensity (BoundedEulerFlow.field w₀ R X) P φ ρ (x, p) ∂spacetimeVolume) = 0 := by
  have hr := InteriorTensorTests.interior_timeProfile hφ Complex.reCLM x
  have hi := InteriorTensorTests.interior_timeProfile hφ Complex.imCLM x
  have hR := ResidualTensorPairing.inner_residual_eq_momentum h1 hTop hsupport hX hP
    hr.1 hr.2.1 hρ hc x 1
  have hI := ResidualTensorPairing.inner_residual_eq_momentum h1 hTop hsupport hX hP
    hi.1 hi.2.1 hρ hc x Complex.I
  have hR0 : (∫ p, momentumDensity (BoundedEulerFlow.field w₀ R X) P
      (TensorMomentumTests.vectorTest (InteriorTensorTests.timeProfile φ Complex.reCLM x) ρ x 1) p
        ∂spacetimeVolume) = 0 := by
    rw [← hR.2, hzero _ hr.1 hr.2.1 hr.2.2 ρ hρ hc]
    simp
  have hI0 : (∫ p, momentumDensity (BoundedEulerFlow.field w₀ R X) P
      (TensorMomentumTests.vectorTest (InteriorTensorTests.timeProfile φ Complex.imCLM x) ρ x Complex.I) p
        ∂spacetimeVolume) = 0 := by
    rw [← hI.2, hzero _ hi.1 hi.2.1 hi.2.2 ρ hρ hc]
    simp
  have heq := funext (centerDensity_eq_coordinate_sum (BoundedEulerFlow.field w₀ R X) P hφ.smooth hρ x)
  rw [heq, integral_add hR.1 hI.1, hR0, hI0, zero_add]

theorem mollified_momentum_eq_zero
    (hlocal : LocalEulerIntegrability (BoundedEulerFlow.field w₀ R X) P)
    {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ) (n : ℕ) :
    (∫ p, momentumDensity (BoundedEulerFlow.field w₀ R X) P
      (SpatialTestMollification.mollify φ n) p ∂spacetimeVolume) = 0 := by
  rw [← integratedTest_mollifier_eq φ n]
  rw [(momentum_pairing_integratedTest hlocal hφ (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n)).2]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall (center_momentum_eq_zero h1 hTop hsupport hX hP hzero hφ
    (MollifierApproximation.contDiff_mollifier n) (MollifierApproximation.hasCompactSupport_mollifier n))

/-- Every genuine interior vector test is recovered by the actual
mollification limit, with no desired mollified equation as a hypothesis. -/
theorem momentum_eq_of_residuals
    (hlocal : LocalEulerIntegrability (BoundedEulerFlow.field w₀ R X) P)
    {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ) :
    (∫ p, momentumDensity (BoundedEulerFlow.field w₀ R X) P φ p ∂spacetimeVolume) = 0 :=
  SpatialTestMollificationLimit.momentum_pairing_eq_zero_of_mollified hlocal hφ
    (mollified_momentum_eq_zero h1 hTop hsupport hX hP hzero hlocal hφ)

theorem hasWeakEulerMomentum_of_residuals
    (hlocal : LocalEulerIntegrability (BoundedEulerFlow.field w₀ R X) P) :
    HasWeakEulerMomentum (BoundedEulerFlow.field w₀ R X) P :=
  ⟨hlocal, fun _ hφ => momentumDensity_integrable hlocal hφ,
    fun _ hφ => momentum_eq_of_residuals h1 hTop hsupport hX hP hzero hlocal hφ⟩

end Construction

end EulerLean.Euler.MollifiedMomentumPairing
