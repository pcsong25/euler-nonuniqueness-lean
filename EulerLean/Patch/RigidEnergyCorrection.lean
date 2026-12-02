import EulerLean.Patch.ClusterImpulse
import EulerLean.Patch.AdaptedRadius

/-!
# The actual internal work in the rigid frame

Source: page77 before (7.4). Actual internal impulse identities remove
translation and identify the rotation work with PLUS Omega/2 times the
actual internal variance rate. Thus its negative in Q-prime is canceled
by adding the source's positive rotation correction. No energy or temporal
variance law is assumed here.
-/

noncomputable section

namespace EulerLean.Patch.RigidEnergyCorrection

open Set Filter MeasureTheory ClusterImpulse AdaptedRadius
open scoped ENNReal

def relativeVelocity {ι : Type*} (μ : ι → Plane → ℝ) (V : ι → Plane)
    (c a : Plane) (Ω : ℝ) (i : ι) : Plane :=
  V i - a - Ω • perp (center (μ i) - c)

theorem internal_work_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0)
    (V : ι → Plane) (c a : Plane) (Ω : ℝ) :
    (∑ i, ε i * inner ℝ (perp (V i)) (internalError ε μ i)) =
      (∑ i, ε i * inner ℝ (perp (relativeVelocity μ V c a Ω i)) (internalError ε μ i)) +
        Ω / 2 * ∑ i, ε i * internalVarianceRate ε μ i := by
  have hlin := linear_impulse ε μ h1 hT
  have hang := (angular_impulse ε μ h1 hT hs).2
  have hconstant (z : Plane) : (∑ i, ε i * inner ℝ z (internalError ε μ i)) = 0 := by
    have h := congrArg (fun v : Plane => inner ℝ z v) hlin
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using h
  have hrow (i : ι) :
      ε i * inner ℝ (perp (relativeVelocity μ V c a Ω i)) (internalError ε μ i) =
        ε i * inner ℝ (perp (V i)) (internalError ε μ i) -
        ε i * inner ℝ (perp a) (internalError ε μ i) +
        Ω * (ε i * inner ℝ (center (μ i)) (internalError ε μ i)) -
        Ω * (ε i * inner ℝ c (internalError ε μ i)) := by
    simp only [relativeVelocity, perp_sub, perp_smul, perp_perp, sub_neg_eq_add,
      inner_add_left, inner_sub_left, real_inner_smul_left, inner_neg_left]
    ring
  have heq : (∑ i, ε i * inner ℝ (perp (relativeVelocity μ V c a Ω i)) (internalError ε μ i)) =
      (∑ i, ε i * inner ℝ (perp (V i)) (internalError ε μ i)) -
      (∑ i, ε i * inner ℝ (perp a) (internalError ε μ i)) +
      Ω * (∑ i, ε i * inner ℝ (center (μ i)) (internalError ε μ i)) -
      Ω * (∑ i, ε i * inner ℝ c (internalError ε μ i)) := by
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib]
  rw [hconstant (perp a), hconstant c, hang] at heq
  nlinarith [heq]

end EulerLean.Patch.RigidEnergyCorrection
