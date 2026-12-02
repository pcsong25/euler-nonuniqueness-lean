import EulerLean.Euler.BoundedEulerLabelDynamics
import EulerLean.Euler.NonlinearOsgoodUniqueness
import EulerLean.Euler.OsgoodFieldCongruence

/-!
# Independence of the actual bounded canonical transport construction

Two actually constructed regularized families may use different label balls.
The actual limit flows are lifted to genuine Banach dynamics on one common
larger label ball. Nonlinear Osgood uniqueness then gives equality on those
labels; actual singular label integrability and canonical identification give
equality of both whole-plane velocity fields at every physical time/point.
No configuration differentiability, comparison, or uniqueness is assumed.

The true anchored ODE uniqueness then identifies forward and inverse maps,
and hence the literal vorticity representatives. This concerns the
constructed canonical transports, before the remaining
singular momentum/pressure and full source solution-class uniqueness proofs.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerUniqueness

open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

theorem fields_eq {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R S : ℝ} (hR : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    (hS : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) S → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)} {Y : ℕ → ℝ → C(Labels S, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    (hY : ∀ n, RegularizedEuler.Conclusion w₀ h1 n S (Y n)) :
    ∀ t ∈ Icc (0 : ℝ) 1, BoundedEulerFlow.field w₀ R X t = BoundedEulerFlow.field w₀ S Y t := by
  let T := max R S
  have hsupp : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) T → w₀ a = 0 := by
    intro a ha
    exact hR a (fun hin => ha ((Metric.closedBall_subset_closedBall (le_max_left R S)) hin))
  obtain ⟨A, V, _, hA0, _, hVi, hAd, hAf, hAv⟩ :=
    BoundedEulerLabelDynamics.exists_limit_label_dynamics h1 hTop hR hX T
  obtain ⟨B, W, _, hB0, _, hWi, hBd, hBf, hBv⟩ :=
    BoundedEulerLabelDynamics.exists_limit_label_dynamics h1 hTop hS hY T
  have hf := (BoundedEulerFlow.flow_properties h1 hTop hR hX).regularFlow
  have hg := (BoundedEulerFlow.flow_properties h1 hTop hS hY).regularFlow
  have hab := NonlinearOsgoodUniqueness.configurations_eq h1 hTop hsupp
    hf.inverse_at hg.inverse_at (hA0.trans hB0.symm) hAd hBd hVi hWi hAf hBf hAv hBv
  intro t ht
  have hlag := NonlinearOsgoodUniqueness.velocities_eq_of_configuration_eq hsupp
    (fun c _ => hAf t ht c) (fun c _ => hBf t ht c) (hab t ht)
  funext x
  have hfint := LagrangianKernel.integrable_and_eq_canonical (hf.inverse_at t ht) h1 hTop x
  have hgint := LagrangianKernel.integrable_and_eq_canonical (hg.inverse_at t ht) h1 hTop x
  calc
    BoundedEulerFlow.field w₀ R X t x = canonicalVelocity (BoundedEulerTransport.vorticity w₀ R X t) x :=
      BoundedEulerTransport.field_eq_canonicalVelocity h1 hTop hR hX t ht x
    _ = LagrangianKernel.velocity w₀ (BoundedEulerFlow.forward w₀ R X t) x := hfint.2.symm
    _ = LagrangianKernel.velocity w₀ (BoundedEulerFlow.forward w₀ S Y t) x := congrFun hlag x
    _ = canonicalVelocity (BoundedEulerTransport.vorticity w₀ S Y t) x := hgint.2
    _ = BoundedEulerFlow.field w₀ S Y t x :=
      (BoundedEulerTransport.field_eq_canonicalVelocity h1 hTop hS hY t ht x).symm

theorem twoTimeFlows_eq {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R S : ℝ} (hR : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    (hS : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) S → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)} {Y : ℕ → ℝ → C(Labels S, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    (hY : ∀ n, RegularizedEuler.Conclusion w₀ h1 n S (Y n))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    Osgood.twoTimeFlow (BoundedEulerFlow.field w₀ R X) t s x =
      Osgood.twoTimeFlow (BoundedEulerFlow.field w₀ S Y) t s x := by
  let U := (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀
  let A := 1 + 2 * U
  let C := (28 * Real.pi + 8) * RegularizedEuler.initialNorm w₀
  have hU : 0 ≤ U := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hbasic : 2 * U ≤ A := by dsimp [A]; linarith
  have hC : 0 ≤ C := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hf := RegularizedVelocityLimit.limitVelocity_properties h1 hTop hR hX
  have hg := RegularizedVelocityLimit.limitVelocity_properties h1 hTop hS hY
  exact Osgood.twoTimeFlow_congr_on_physical_interval hU hA hC hbasic hf.2.1 hg.2.1
    hf.2.2.1 hg.2.2.1 (hf.2.2.2 A hA1) (hg.2.2.2 A hA1)
    (fields_eq h1 hTop hR hS hX hY) hs ht x

theorem forward_inverse_eq {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R S : ℝ} (hR : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    (hS : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) S → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)} {Y : ℕ → ℝ → C(Labels S, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    (hY : ∀ n, RegularizedEuler.Conclusion w₀ h1 n S (Y n)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      BoundedEulerFlow.forward w₀ R X t = BoundedEulerFlow.forward w₀ S Y t ∧
      BoundedEulerFlow.inverse w₀ R X t = BoundedEulerFlow.inverse w₀ S Y t := by
  intro t ht
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  exact ⟨funext fun x => twoTimeFlows_eq h1 hTop hR hS hX hY hz ht x,
    funext fun x => twoTimeFlows_eq h1 hTop hR hS hX hY ht hz x⟩

theorem vorticities_eq {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R S : ℝ} (hR : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    (hS : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) S → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)} {Y : ℕ → ℝ → C(Labels S, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    (hY : ∀ n, RegularizedEuler.Conclusion w₀ h1 n S (Y n)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      BoundedEulerTransport.vorticity w₀ R X t = BoundedEulerTransport.vorticity w₀ S Y t := by
  intro t ht
  have hi := (forward_inverse_eq h1 hTop hR hS hX hY t ht).2
  funext x
  exact congrArg w₀ (congrFun hi x)

end EulerLean.Euler.BoundedEulerUniqueness
