import EulerLean.Euler.CanonicalJointContinuity
import EulerLean.Euler.OsgoodPicard

/-!
# Actual trajectories of a prescribed bounded-vorticity canonical field

This is a constructive analytic prerequisite for the bounded-vorticity argument
near Lemma 6.2, PDF pp.63–64. One actual real vorticity representative has strong
`L¹` and `L³` paths and genuinely uniformly bounded `L¹ + L∞` norms. Joint velocity
continuity, the Osgood modulus, and existence and interval uniqueness of every
canonical trajectory follow from these vorticity hypotheses. The prescribed
vorticity is not asserted to solve Euler, and no measure preservation is claimed.
-/

namespace EulerLean.Euler

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- One genuine finite vorticity norm bound gives one actual bounded speed. -/
theorem norm_canonicalVelocity_le_uniform_one_top
    {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    {M : ℝ} (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal ≤ M) (x : Plane) :
    ‖canonicalVelocity ω x‖ ≤ (2 * Real.pi + 1) * M := by
  have hone : (eLpNorm ω 1 volume).toReal ≤ M :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hM
  have htop : (eLpNorm ω ⊤ volume).toReal ≤ M :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hM
  apply (norm_canonicalVelocity_le_one_top h1 hTop x).trans
  nlinarith [mul_le_mul_of_nonneg_left htop (by positivity : 0 ≤ 2 * Real.pi)]

/-- Every initial point has an actual `C¹`, absolutely continuous trajectory of
this same canonical field on all of `[0,1]`. The integral equation has genuine
absolute-integrability certificates. Uniqueness compares all absolutely continuous
a.e.-ODE trajectories on the physical interval, allowing arbitrary extensions
outside that interval. No velocity-continuity or trajectory-existence oracle is
among the hypotheses. -/
theorem exists_canonical_trajectory_unique
    {ω : ℝ → Plane → ℝ} (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) (x₀ : Plane) :
    ∃ u : ℝ → Plane, ContDiff ℝ 1 u ∧ u 0 = x₀ ∧ AbsolutelyContinuousOnInterval u 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun s ↦ canonicalVelocity (ω s) (u s)) volume 0 t ∧
        u t = x₀ + ∫ s in (0 : ℝ)..t, canonicalVelocity (ω s) (u s) ∧
        HasDerivAt u (canonicalVelocity (ω t) (u t)) t ∧
        ‖u t - x₀‖ ≤ ((2 * Real.pi + 1) * M) * t) ∧
      ∀ v : ℝ → Plane, AbsolutelyContinuousOnInterval v 0 1 → v 0 = x₀ →
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
          HasDerivAt v (canonicalVelocity (ω t) (v t)) t) →
        ∀ t ∈ Icc (0 : ℝ) 1, v t = u t := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 (by constructor <;> norm_num))
  let U : ℝ := (2 * Real.pi + 1) * M
  let A : ℝ := max 1 (2 * U)
  let C : ℝ := (28 * Real.pi + 8) * M
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) : ‖canonicalVelocity (ω t) x‖ ≤ U :=
    norm_canonicalVelocity_le_uniform_one_top (h1.memLp t ht) (hTop t ht) (hM t ht) x
  have hrange : 2 * U * 1 ≤ A := by simpa only [mul_one] using le_max_right (1 : ℝ) (2 * U)
  have hmod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
      ‖canonicalVelocity (ω t) x - canonicalVelocity (ω t) y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖ :=
    Osgood.canonicalVelocity_sub_le_osgood (h1.memLp t ht) (hTop t ht) (hM t ht)
      (le_max_left _ _) x y hxy
  obtain ⟨u, hu1, hu0, huac, hueq⟩ := Osgood.exists_trajectory_of_bounded_osgood_on_interval
    (F := fun t x ↦ canonicalVelocity (ω t) x)
    (by norm_num : (0 : ℝ) ≤ 1) hU hA hC
    (continuousOn_canonicalVelocity_spacetime h1 h3 hTop) hspeed hrange hmod x₀
  refine ⟨u, hu1, hu0, huac, hueq, ?_⟩
  intro v hv hv0 hvode
  have huode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt u (canonicalVelocity (ω t) (u t)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hueq t ⟨ht.1.le, ht.2.le⟩).2.2.1
  exact Osgood.canonical_trajectories_unique (by norm_num) h1.memLp hTop hM hv huac
    (hv0.trans hu0.symm) hvode huode

end EulerLean.Euler
