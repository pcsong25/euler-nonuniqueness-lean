import EulerLean.Euler.RegularizedLagrangianField
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Integral and absolutely continuous regularized Lagrangian trajectories

This is a direct application of the actual Banach-space Volterra construction
imported and attributed in `RegularizedLagrangianField`, followed by genuine
FTC and derivative bounds. The kernel here is bounded and Lipschitz. These
are regularized interaction trajectories; no singular Euler solution or
measure-preserving flow is asserted.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace EulerLean.RegularizedLagrangianField

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} {w : Ω → ℝ} {k : Plane → Plane} {L : ℝ≥0} {B : ℝ}

/-- Genuine time integrability and the actual Banach-space integral equation
hold for either order of two physical times. -/
theorem trajectory_integral_equation (hw : Integrable w μ) (hk : LipschitzWith L k)
    (hB : ∀ z, ‖k z‖ ≤ B) {a b : ℝ} {X : ℝ → C(Ω, Plane)} (hcont : Continuous X)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (interactionForce hw hk hB (X t)) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun r => interactionForce hw hk hB (X r)) volume s t ∧
      X t = X s + ∫ r in s..t, interactionForce hw hk hB (X r) := by
  have hint : IntervalIntegrable (fun r => interactionForce hw hk hB (X r)) volume s t :=
    ((lipschitzWith_interactionForce hw hk hB).continuous.comp hcont).intervalIntegrable s t
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hX r (uIcc_subset_Icc hs ht hr)) hint]
  abel

/-- The constructed velocity bound implies absolute continuity of the
configuration curve, with no assumed AC or displacement property. -/
theorem trajectory_absolutelyContinuous (hw : Integrable w μ) (hk : LipschitzWith L k)
    (hB : ∀ z, ‖k z‖ ≤ B) {a b : ℝ} (hab : a ≤ b) {X : ℝ → C(Ω, Plane)}
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (interactionForce hw hk hB (X t)) t) :
    AbsolutelyContinuousOnInterval X a b := by
  have hB0 : 0 ≤ B := (norm_nonneg (k 0)).trans (hB 0)
  let K : ℝ≥0 := ⟨B, hB0⟩ * densityL1Norm w μ
  have hLip : LipschitzOnWith K X (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hX t ht).hasDerivWithinAt)
      (fun t _ => by
        change ‖interactionForce hw hk hB (X t)‖₊ ≤ K
        exact_mod_cast norm_interactionForce_le hw hk hB (X t))
  exact hLip.absolutelyContinuousOnInterval

/-- The actual regularized interaction has a continuous, absolutely
continuous-in-time solution through every continuous initial configuration,
with ordinary derivatives at every physical time and the actual integral
equation in either time order. -/
theorem exists_integral_trajectory (hw : Integrable w μ) (hk : LipschitzWith L k)
    (hB : ∀ z, ‖k z‖ ≤ B) {a b : ℝ} (t₀ : Icc a b) (X₀ : C(Ω, Plane)) :
    ∃ X : ℝ → C(Ω, Plane), Continuous X ∧ X t₀ = X₀ ∧
      AbsolutelyContinuousOnInterval X a b ∧
      (∀ t ∈ Icc a b, HasDerivAt X (interactionForce hw hk hB (X t)) t) ∧
      (∀ t ∈ Icc a b, ∀ c : Ω,
        Integrable (fun d => w d • k (X t c - X t d)) μ ∧
        HasDerivAt (fun s => X s c) (∫ d, w d • k (X t c - X t d) ∂μ) t) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        IntervalIntegrable (fun r => interactionForce hw hk hB (X r)) volume s t ∧
          X t = X s + ∫ r in s..t, interactionForce hw hk hB (X r) := by
  obtain ⟨X, hcont, hinit, hX⟩ := exists_trajectory hw hk hB t₀ X₀
  exact ⟨X, hcont, hinit,
    trajectory_absolutelyContinuous hw hk hB (t₀.2.1.trans t₀.2.2) hX, hX,
    fun t ht c => ⟨integrable_velocityAt hw hk hB (X t) (X t c),
      hasDerivAt_label hw hk hB (hX t ht) c⟩,
    fun _ hs _ ht => trajectory_integral_equation hw hk hB hcont hX hs ht⟩

end EulerLean.RegularizedLagrangianField
