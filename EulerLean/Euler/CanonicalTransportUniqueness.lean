import EulerLean.Euler.CanonicalLabelDynamics
import EulerLean.Euler.NonlinearOsgoodUniqueness
import EulerLean.Euler.OsgoodFieldCongruence

/-!
# Nonlinear uniqueness of actual bounded canonical transports

Both prescribed canonical flows are genuinely constructed from their
vorticity paths. Their actual compact-label Banach lifts and singular force
identities feed the proved nonlinear Osgood comparison, with the same datum.
Actual transported singular integrals then identify the whole-plane fields.
No Banach differentiability, measure preservation, force identity or field
equality is supplied as a uniqueness hypothesis. The bridges from the full
Euler evolution class to these path/transport data are separate theorems.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalTransportUniqueness

open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

section Canonical

variable {w₀ : Plane → ℝ} (hw1 : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {ω ν : ℝ → Plane → ℝ}
  (hω1 : StrongLpPath ω 1 le_rfl volume) (hω3 : StrongLpPath ω 3 (by norm_num) volume)
  (hωTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) {Mω : ℝ}
  (hMω : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ Mω)
  (htω : Flow.ExactTransport ω w₀ (CanonicalRegularFlow.forward ω))
  (hν1 : StrongLpPath ν 1 le_rfl volume) (hν3 : StrongLpPath ν 3 (by norm_num) volume)
  (hνTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ν t) ⊤ volume) {Mν : ℝ}
  (hMν : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ν t) 1 volume).toReal + (eLpNorm (ν t) ⊤ volume).toReal ≤ Mν)
  (htν : Flow.ExactTransport ν w₀ (CanonicalRegularFlow.forward ν))

include hw1 hwTop hsupport hω1 hω3 hωTop hMω htω hν1 hν3 hνTop hMν htν

theorem velocities_eq : ∀ t ∈ Icc (0 : ℝ) 1,
    canonicalVelocity (ω t) = canonicalVelocity (ν t) := by
  obtain ⟨A, V, _, hA0, _, hVi, hAd, hAf, hAv⟩ :=
    CanonicalLabelDynamics.exists_label_dynamics hω1 hω3 hωTop hMω hw1 hwTop htω R
  obtain ⟨B, W, _, hB0, _, hWi, hBd, hBf, hBv⟩ :=
    CanonicalLabelDynamics.exists_label_dynamics hν1 hν3 hνTop hMν hw1 hwTop htν R
  have hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) =>
    CanonicalRegularFlow.inverse_at hω1 hω3 hωTop hMω ht
  have hg := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) =>
    CanonicalRegularFlow.inverse_at hν1 hν3 hνTop hMν ht
  have hab := NonlinearOsgoodUniqueness.configurations_eq hw1 hwTop hsupport
    hf hg (hA0.trans hB0.symm) hAd hBd hVi hWi hAf hBf hAv hBv
  intro t ht
  have hlag := NonlinearOsgoodUniqueness.velocities_eq_of_configuration_eq hsupport
    (fun c _ => hAf t ht c) (fun c _ => hBf t ht c) (hab t ht)
  funext x
  exact ((CanonicalLabelDynamics.integrable_and_eq_canonical hω1 hω3 hωTop hMω
    hw1 hwTop htω t ht x).2.2).symm.trans
      ((congrFun hlag x).trans
        (CanonicalLabelDynamics.integrable_and_eq_canonical hν1 hν3 hνTop hMν
          hw1 hwTop htν t ht x).2.2)

/-- Equality of the actual fields identifies every anchored canonical
map, including the true forward and inverse maps. -/
theorem twoTimeFlows_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : Plane) : canonicalTwoTimeFlow ω t s x = canonicalTwoTimeFlow ν t s x := by
  let M := max Mω Mν
  have hωM : ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M :=
    fun t ht => (hMω t ht).trans (le_max_left _ _)
  have hνM : ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (ν t) 1 volume).toReal + (eLpNorm (ν t) ⊤ volume).toReal ≤ M :=
    fun t ht => (hMν t ht).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hωM 0 (by norm_num))
  let U := (2 * Real.pi + 1) * M
  let A := 1 + 2 * U
  let C := (28 * Real.pi + 8) * M
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hbasic : 2 * U ≤ A := by dsimp [A]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf : ContinuousOn (Function.uncurry (fun t => canonicalVelocity (ω t)))
      (Icc (0 : ℝ) 1 ×ˢ univ) := continuousOn_canonicalVelocity_spacetime hω1 hω3 hωTop
  have hg : ContinuousOn (Function.uncurry (fun t => canonicalVelocity (ν t)))
      (Icc (0 : ℝ) 1 ×ˢ univ) := continuousOn_canonicalVelocity_spacetime hν1 hν3 hνTop
  have hsω : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖canonicalVelocity (ω t) y‖ ≤ U :=
    fun t ht y => norm_canonicalVelocity_le_uniform_one_top (hω1.memLp t ht) (hωTop t ht) (hωM t ht) y
  have hsν : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖canonicalVelocity (ν t) y‖ ≤ U :=
    fun t ht y => norm_canonicalVelocity_le_uniform_one_top (hν1.memLp t ht) (hνTop t ht) (hνM t ht) y
  have hmω : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y z, ‖y - z‖ ≤ A →
      ‖canonicalVelocity (ω t) y - canonicalVelocity (ω t) z‖ ≤ C * Osgood.osgoodModulus A ‖y - z‖ :=
    fun t ht y z hyz => Osgood.canonicalVelocity_sub_le_osgood (hω1.memLp t ht) (hωTop t ht)
      (hωM t ht) hA1 y z hyz
  have hmν : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y z, ‖y - z‖ ≤ A →
      ‖canonicalVelocity (ν t) y - canonicalVelocity (ν t) z‖ ≤ C * Osgood.osgoodModulus A ‖y - z‖ :=
    fun t ht y z hyz => Osgood.canonicalVelocity_sub_le_osgood (hν1.memLp t ht) (hνTop t ht)
      (hνM t ht) hA1 y z hyz
  exact Osgood.twoTimeFlow_congr_on_physical_interval hU hA hC hbasic hf hg hsω hsν hmω hmν
    (velocities_eq hw1 hwTop hsupport hω1 hω3 hωTop hMω htω hν1 hν3 hνTop hMν htν) hs ht x

theorem forward_inverse_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    CanonicalRegularFlow.forward ω t = CanonicalRegularFlow.forward ν t ∧
      CanonicalRegularFlow.inverse ω t = CanonicalRegularFlow.inverse ν t := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  exact ⟨funext fun x => twoTimeFlows_eq hw1 hwTop hsupport hω1 hω3 hωTop hMω htω
    hν1 hν3 hνTop hMν htν hz ht x,
    funext fun x => twoTimeFlows_eq hw1 hwTop hsupport hω1 hω3 hωTop hMω htω
      hν1 hν3 hνTop hMν htν ht hz x⟩

end Canonical

end EulerLean.Euler.CanonicalTransportUniqueness
