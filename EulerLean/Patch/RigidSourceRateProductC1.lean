import EulerLean.Patch.ClusterSourceEnergyRateC1
import EulerLean.Patch.RigidEnergyRateEstimateC1

/-!
# The actual radial rigid source rate and the variance product rule

Source: PDF p.77 before (7.4). The already-proved internal impulse
identities remove frame translation and cancel precisely the internal
rotation work. The radial centered material terms remain IDENTICAL on
both sides, at the same original slice, bases and spatially frozen
directions. The correction has positive Omega/2 coefficient.

This is selected-slice finite algebra from actual current L1/top and one
coarse carrier. It asserts no temporal variance law, center jet, Pe time
jet, material jet, integrability in time, or corrected-energy evolution.
-/

noncomputable section
namespace EulerLean.Patch.RigidSourceRateProductC1

open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped ENNReal Topology

/-- The genuine internal-work identity converts the actual radial rigid
rate into the exact finite variance-product expression. -/
theorem sourceRate_eq_productRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ)
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i t x = 0) :
    RigidEnergyRateEstimateC1.radialSourceRate ε μ u P c a Ω t =
      ClusterSourceEnergyRateC1.radialSourceRate ε μ u P t +
        deriv Ω t / 2 * RigidClusterEnergyTransport.signedVariance ε μ t +
        Ω t / 2 * RigidClusterEnergyTransport.signedVarianceRate ε μ u t := by
  have hw := RigidEnergyCorrection.internal_work_eq ε (fun i => μ i t) h1 hTop hs
    (PointEnergyVelocity.pointVelocity ε (centers μ) P t) (c t) (a t) (Ω t)
  change (∑ i, ε i * inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
      (CentroidDynamics.internalError ε μ i t)) = _ at hw
  simp only [RigidEnergyRateEstimateC1.radialSourceRate, ClusterSourceEnergyRateC1.radialSourceRate,
    RigidClusterEnergyTransport.signedVarianceRate, ClusterVarianceDynamics.sourceRate,
    mul_add, Finset.sum_add_distrib]
  rw [hw]
  dsimp only [CentroidDynamics.internalError]
  ring

end EulerLean.Patch.RigidSourceRateProductC1
