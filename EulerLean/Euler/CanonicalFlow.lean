import EulerLean.Euler.OsgoodFlow
import EulerLean.Euler.CanonicalTrajectory

/-!
# Actual canonical two-time maps from genuine vorticity paths

The same prescribed vorticity has genuine strong `L¹` and `L³` paths and
uniform finite `L¹ + L∞` bounds. Joint canonical velocity continuity and its
actual Osgood modulus supply every field hypothesis of the constructed maps.
The cocycle and pointwise inverse identities are conclusions. No measure
preservation, nonlinear Euler solution, or flow continuity in labels is claimed.
-/

noncomputable section

namespace EulerLean.Euler

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The constructed two-time map of the actual canonical convolution. -/
def canonicalTwoTimeFlow (ω : ℝ → Plane → ℝ) (t s : ℝ) (x : Plane) : Plane :=
  Osgood.twoTimeFlow (fun r y ↦ canonicalVelocity (ω r) y) t s x

/-- Genuine vorticity path and norm hypotheses imply the actual trajectory,
FTC, cocycle and pointwise inverse properties. In particular, no velocity
continuity or map existence is granted as an extra hypothesis. -/
theorem canonicalTwoTimeFlow_properties
    {ω : ℝ → Plane → ℝ} (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) :
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      ContDiff ℝ 1 (fun t ↦ canonicalTwoTimeFlow ω t s x) ∧
      canonicalTwoTimeFlow ω s s x = x ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun r ↦ canonicalTwoTimeFlow ω r s x)
          (canonicalVelocity (ω t) (canonicalTwoTimeFlow ω t s x)) t ∧
        ‖canonicalTwoTimeFlow ω t s x - x‖ ≤ ((2 * Real.pi + 1) * M) * |t - s| ∧
        IntervalIntegrable (fun r ↦ canonicalVelocity (ω r) (canonicalTwoTimeFlow ω r s x)) volume s t ∧
        canonicalTwoTimeFlow ω t s x = x + ∫ r in s..t,
          canonicalVelocity (ω r) (canonicalTwoTimeFlow ω r s x)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      canonicalTwoTimeFlow ω t r (canonicalTwoTimeFlow ω r s x) = canonicalTwoTimeFlow ω t s x) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Bijective (canonicalTwoTimeFlow ω t s) ∧ ∀ x : Plane,
        canonicalTwoTimeFlow ω s t (canonicalTwoTimeFlow ω t s x) = x ∧
        canonicalTwoTimeFlow ω t s (canonicalTwoTimeFlow ω s t x) = x := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 (by constructor <;> norm_num))
  let U : ℝ := (2 * Real.pi + 1) * M
  let A : ℝ := max 1 (2 * U)
  let C : ℝ := (28 * Real.pi + 8) * M
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrange : 2 * U ≤ A := le_max_right _ _
  have hF : ContinuousOn (Function.uncurry (fun t x ↦ canonicalVelocity (ω t) x))
      (Icc (0 : ℝ) 1 ×ˢ univ) := continuousOn_canonicalVelocity_spacetime h1 h3 hTop
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖canonicalVelocity (ω t) x‖ ≤ U :=
    norm_canonicalVelocity_le_uniform_one_top (h1.memLp t ht) (hTop t ht) (hM t ht) x
  have hmod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
      ‖canonicalVelocity (ω t) x - canonicalVelocity (ω t) y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖ :=
    Osgood.canonicalVelocity_sub_le_osgood (h1.memLp t ht) (hTop t ht) (hM t ht)
      (le_max_left _ _) x y hxy
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x
    refine ⟨Osgood.twoTimeFlow_contDiff hU hA hC hrange hF hspeed hmod hs x,
      Osgood.twoTimeFlow_diag hU hA hC hrange hF hspeed hmod hs x, ?_⟩
    intro t ht
    have hFTC := Osgood.twoTimeFlow_integral_equation hU hA hC hrange hF hspeed hmod hs ht x
    exact ⟨Osgood.twoTimeFlow_hasDerivAt hU hA hC hrange hF hspeed hmod hs ht x,
      Osgood.twoTimeFlow_displacement hU hA hC hrange hF hspeed hmod hs ht x, hFTC⟩
  · intro s hs r hr t ht x
    exact Osgood.twoTimeFlow_cocycle hU hA hC hrange hF hspeed hmod hs hr ht x
  · intro s hs t ht
    exact ⟨Osgood.twoTimeFlow_bijective hU hA hC hrange hF hspeed hmod hs ht,
      fun x ↦ Osgood.twoTimeFlow_inverse hU hA hC hrange hF hspeed hmod hs ht x⟩

end EulerLean.Euler
