import EulerLean.Euler.OsgoodFlowContinuity
import EulerLean.Euler.CanonicalFlow

/-!
# Joint continuity and measurability of the actual canonical maps

Only genuine vorticity paths and finite norm bounds are hypotheses. The
Osgood stability threshold, speed and cocycle prove continuity in terminal
time, anchor time and label of the same maps constructed in `CanonicalFlow`.
Measure preservation and nonlinear Euler existence remain separate obligations.
-/

namespace EulerLean.Euler

open Set Filter MeasureTheory
open scoped Topology ENNReal

section Canonical

variable {ω : ℝ → Plane → ℝ}
  (h1 : StrongLpPath ω 1 le_rfl volume) (h3 : StrongLpPath ω 3 (by norm_num) volume)
  (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) {M : ℝ}
  (hM : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)

include h1 h3 hTop hM

/-- Actual joint continuity follows from the actual vorticity classes and
norm bounds; no flow continuity or stability is among the hypotheses. -/
theorem continuous_canonicalTwoTimeFlow :
    Continuous (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦
      canonicalTwoTimeFlow ω p.1 p.2.1 p.2.2) := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 (by constructor <;> norm_num))
  let U : ℝ := (2 * Real.pi + 1) * M
  let A : ℝ := 1 + 2 * U
  let C : ℝ := (28 * Real.pi + 8) * M
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF : ContinuousOn (Function.uncurry (fun t x ↦ canonicalVelocity (ω t) x))
      (Icc (0 : ℝ) 1 ×ˢ univ) := continuousOn_canonicalVelocity_spacetime h1 h3 hTop
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖canonicalVelocity (ω t) x‖ ≤ U :=
    norm_canonicalVelocity_le_uniform_one_top (h1.memLp t ht) (hTop t ht) (hM t ht) x
  have hmod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
      ‖canonicalVelocity (ω t) x - canonicalVelocity (ω t) y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖ :=
    Osgood.canonicalVelocity_sub_le_osgood (h1.memLp t ht) (hTop t ht) (hM t ht)
      (by dsimp [A]; linarith) x y hxy
  exact Osgood.continuous_twoTimeFlow hU hA hC (by rfl) hF hspeed hmod

/-- Joint measurability of all physical parameters is a consequence of the
proved continuity of the same actual maps. -/
theorem measurable_canonicalTwoTimeFlow :
    Measurable (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦
      canonicalTwoTimeFlow ω p.1 p.2.1 p.2.2) :=
  (continuous_canonicalTwoTimeFlow h1 h3 hTop hM).measurable

/-- Both the forward family from time zero and the genuine inverse family
are jointly continuous on physical time times the whole plane. -/
theorem continuous_canonical_forward_inverse :
    Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ canonicalTwoTimeFlow ω p.1 0 p.2) ∧
      Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ canonicalTwoTimeFlow ω 0 p.1 p.2) := by
  let z : Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  have hj := continuous_canonicalTwoTimeFlow h1 h3 hTop hM
  exact ⟨hj.comp (show Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ (p.1, z, p.2)) by fun_prop),
    hj.comp (show Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ (z, p.1, p.2)) by fun_prop)⟩

/-- These are the actual joint forward/inverse measurability obligations;
no measure-preserving conclusion is inserted. -/
theorem measurable_canonical_forward_inverse :
    Measurable (fun p : Icc (0 : ℝ) 1 × Plane ↦ canonicalTwoTimeFlow ω p.1 0 p.2) ∧
      Measurable (fun p : Icc (0 : ℝ) 1 × Plane ↦ canonicalTwoTimeFlow ω 0 p.1 p.2) :=
  ⟨(continuous_canonical_forward_inverse h1 h3 hTop hM).1.measurable,
    (continuous_canonical_forward_inverse h1 h3 hTop hM).2.measurable⟩

end Canonical

end EulerLean.Euler
