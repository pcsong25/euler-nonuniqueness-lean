import EulerLean.Euler.BoundedEulerTransport
import EulerLean.Euler.ContinuousLabelDynamics

/-!
# Actual Banach label dynamics of the constructed singular transport

The velocity along the actual limit flow is jointly continuous on compact
labels. Its genuine complete-Banach primitive has a continuous derivative.
The actual pointwise Osgood trajectory FTC identifies that primitive with
the constructed forward flow. Actual MP and canonical transport then identify
its derivative with the singular Lagrangian interaction. No differentiability,
configuration equation, or nonlinear uniqueness oracle is assumed.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerLabelDynamics

open Set Filter MeasureTheory CompactLabelTransport ContinuousLabelDynamics
open scoped ENNReal Topology

/-- The actual singular transport has a genuine C1 compact-label
configuration, actual time-integrable derivative and the exact singular
label ODE. The hypotheses only describe the already constructed regularized
family and initial datum, and are discharged by its existing constructor. -/
theorem exists_limit_label_dynamics {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) (S : ℝ) :
    ∃ Y V : ℝ → C(Labels S, Plane),
      ContDiff ℝ 1 Y ∧ Y 0 = initialConfiguration S ∧ Continuous V ∧
      IntervalIntegrable V volume 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Y (V t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Labels S,
        Y t a = BoundedEulerFlow.forward w₀ R X t a) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Labels S,
        V t a = LagrangianKernel.velocity w₀ (BoundedEulerFlow.forward w₀ R X t) (Y t a) := by
  let U := (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀
  let A := 1 + 2 * U
  let C := (28 * Real.pi + 8) * RegularizedEuler.initialNorm w₀
  have hU : 0 ≤ U := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hbasic : 2 * U ≤ A := by dsimp [A]; linarith
  have hC : 0 ≤ C := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hp := RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX
  have hF : ContinuousOn (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      (Icc (0 : ℝ) 1 ×ˢ univ) := hp.2.1
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖BoundedEulerFlow.field w₀ R X t x‖ ≤ U := hp.2.2.1
  have hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖BoundedEulerFlow.field w₀ R X t x - BoundedEulerFlow.field w₀ R X t y‖ ≤
        C * Osgood.osgoodModulus A ‖x - y‖ := hp.2.2.2 A hA1
  have hf := BoundedEulerFlow.flow_properties h1 hTop hsupport hX
  have hforward : Continuous (fun p : Icc (0 : ℝ) 1 × Labels S =>
      BoundedEulerFlow.forward w₀ R X p.1 p.2) :=
    hf.forward_continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hparam : Continuous (fun p : Icc (0 : ℝ) 1 × Labels S =>
      ((p.1 : ℝ), BoundedEulerFlow.forward w₀ R X p.1 p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk hforward
  have hv : Continuous (fun p : Icc (0 : ℝ) 1 × Labels S =>
      BoundedEulerFlow.field w₀ R X p.1 (BoundedEulerFlow.forward w₀ R X p.1 p.2)) :=
    hF.comp_continuous
      (f := fun p : Icc (0 : ℝ) 1 × Labels S =>
        ((p.1 : ℝ), BoundedEulerFlow.forward w₀ R X p.1 p.2)) hparam
      (fun p => ⟨p.1.2, mem_univ _⟩)
  let v : C(Icc (0 : ℝ) 1 × Labels S, Plane) := ⟨_, hv⟩
  let Y := configuration (initialConfiguration S) v
  let V := extendedVelocity v
  have hV : Continuous V := continuous_extendedVelocity v
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (a : Labels S) :
      Y t a = BoundedEulerFlow.forward w₀ R X t a := by
    have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hpoint := (Osgood.twoTimeFlow_integral_equation hU hA hC hbasic hF hspeed hmod hz ht (a : Plane)).2
    have hpoint' : BoundedEulerFlow.forward w₀ R X t a = (a : Plane) +
        ∫ s in (0 : ℝ)..t, BoundedEulerFlow.field w₀ R X s
          (BoundedEulerFlow.forward w₀ R X s a) := hpoint
    calc
      Y t a = (a : Plane) + ∫ s in (0 : ℝ)..t, V s a := configuration_apply _ v t a
      _ = (a : Plane) + ∫ s in (0 : ℝ)..t, BoundedEulerFlow.field w₀ R X s
          (BoundedEulerFlow.forward w₀ R X s a) := by
        apply congrArg (fun z : Plane => (a : Plane) + z)
        apply intervalIntegral.integral_congr
        intro s hs
        exact extendedVelocity_of_mem v (uIcc_subset_Icc hz ht hs) a
      _ = BoundedEulerFlow.forward w₀ R X t a := hpoint'.symm
  refine ⟨Y, V, contDiff_configuration _ v, configuration_initial _ v, hV,
    hV.intervalIntegrable 0 1, fun t _ => hasDerivAt_configuration _ v t, heq, ?_⟩
  intro t ht a
  have hlag := (LagrangianKernel.integrable_and_eq_canonical
    (hf.regularFlow.inverse_at t ht) h1 hTop (BoundedEulerFlow.forward w₀ R X t a)).2
  calc
    V t a = BoundedEulerFlow.field w₀ R X t (BoundedEulerFlow.forward w₀ R X t a) :=
      extendedVelocity_of_mem v ht a
    _ = canonicalVelocity (BoundedEulerTransport.vorticity w₀ R X t)
        (BoundedEulerFlow.forward w₀ R X t a) :=
      BoundedEulerTransport.field_eq_canonicalVelocity h1 hTop hsupport hX t ht _
    _ = LagrangianKernel.velocity w₀ (BoundedEulerFlow.forward w₀ R X t)
        (BoundedEulerFlow.forward w₀ R X t a) := hlag.symm
    _ = _ := congrArg (LagrangianKernel.velocity w₀ (BoundedEulerFlow.forward w₀ R X t))
      (heq t ht a).symm

end EulerLean.Euler.BoundedEulerLabelDynamics
