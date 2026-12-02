import EulerLean.Euler.RegularizedVelocityLimit
import EulerLean.Euler.OsgoodFlowLimit

/-!
# Actual limit flows of the constructed regularized Euler family

The smooth derivative and trace-zero conditions are derived from the actual
regularized kernels and label integrals. The proved uniform velocity limit
then gives genuine convergence of the whole-plane forward and inverse maps
and an actual measure-preserving regular flow. No limit-flow, convergence or
Jacobian assumption is supplied. Canonical identification of its transported
vorticity and the singular momentum equation remain separate steps.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerFlow

open Set Filter MeasureTheory CompactLabelTransport PDE.Analysis.ODE
open scoped ENNReal NNReal Topology

def field (w₀ : Plane → ℝ) (R : ℝ) (X : ℕ → ℝ → C(Labels R, Plane)) : ℝ → Plane → Plane :=
  RegularizedVelocityLimit.limitVelocity w₀ R X

def forward (w₀ : Plane → ℝ) (R : ℝ) (X : ℕ → ℝ → C(Labels R, Plane)) : ℝ → Plane → Plane :=
  OsgoodFlowLimit.forward (field w₀ R X)

def inverse (w₀ : Plane → ℝ) (R : ℝ) (X : ℕ → ℝ → C(Labels R, Plane)) : ℝ → Plane → Plane :=
  OsgoodFlowLimit.inverse (field w₀ R X)

def approximateDerivative (n : ℕ) (w₀ : Plane → ℝ) (R : ℝ) (X : ℝ → C(Labels R, Plane)) :
    ℝ → Plane → Plane →L[ℝ] Plane :=
  RegularizedVelocityFlow.derivative (RegularizedKernel.gradientSequence n)
    (weight R w₀) (labelMeasure R) X

def derivativeBound (n : ℕ) (w₀ : Plane → ℝ) (R : ℝ) : ℝ≥0 :=
  RegularizedEuler.kernelL n * RegularizedLagrangianField.densityL1Norm (weight R w₀) (labelMeasure R)

theorem approximate_isC1FieldOn {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume)
    {n : ℕ} {R : ℝ} {X : ℝ → C(Labels R, Plane)}
    (hX : RegularizedEuler.Conclusion w₀ h1 n R X) :
    IsC1FieldOn (RegularizedEuler.velocity n R w₀ X) (approximateDerivative n w₀ R X) 0 1
      (derivativeBound n w₀ R) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hk := RegularizedKernel.sequence_isC1FieldOn n 0 1
  exact RegularizedVelocityFlow.isC1FieldOn
    (integrable_weight (memLp_one_iff_integrable.mp h1))
    (fun z => hk.hasFDerivAt 0 hz z)
    (RegularizedKernel.continuous_gradient (MollifierApproximation.contDiff_mollifier n)
      (MollifierApproximation.hasCompactSupport_mollifier n))
    (fun z => hk.norm_le 0 hz z) (RegularizedKernel.norm_kernelSequence_le n)
    hX.configuration_continuous 0 1

theorem trace_approximateDerivative {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume)
    (n : ℕ) (R : ℝ) (X : ℝ → C(Labels R, Plane)) (t : ℝ) (x : Plane) :
    LinearMap.trace ℝ Plane (approximateDerivative n w₀ R X t x).toLinearMap = 0 := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hk := RegularizedKernel.sequence_isC1FieldOn n 0 1
  exact RegularizedVelocityFlow.trace_derivative_eq_zero
    (integrable_weight (memLp_one_iff_integrable.mp h1))
    (RegularizedKernel.continuous_gradient (MollifierApproximation.contDiff_mollifier n)
      (MollifierApproximation.hasCompactSupport_mollifier n))
    (fun z => hk.norm_le 0 hz z) (RegularizedKernel.trace_gradientSequence_eq_zero n) X t x

structure Conclusion (w₀ : Plane → ℝ) (R : ℝ) (X : ℕ → ℝ → C(Labels R, Plane)) : Prop where
  regularFlow : Flow.IsInvertibleRegularLagrangianFlow (field w₀ R X) (forward w₀ R X) (inverse w₀ R X)
  forward_continuous : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => forward w₀ R X p.1 p.2)
  inverse_continuous : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => inverse w₀ R X p.1 p.2)
  forward_convergence : TendstoUniformlyOn
    (fun n (p : ℝ × Plane) => RegularizedEuler.forward n R w₀ (X n) p.1 p.2)
    (Function.uncurry (forward w₀ R X)) atTop (Icc (0 : ℝ) 1 ×ˢ univ)
  inverse_convergence : TendstoUniformlyOn
    (fun n (p : ℝ × Plane) => RegularizedEuler.inverse n R w₀ (X n) p.1 p.2)
    (Function.uncurry (inverse w₀ R X)) atTop (Icc (0 : ℝ) 1 ×ˢ univ)
  inverse_displacement : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
    ‖inverse w₀ R X t x - x‖ ≤ (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀
  approximate_inverse_displacement : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
    ‖RegularizedEuler.inverse n R w₀ (X n) t x - x‖ ≤ (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀
  inverse_initial : ∀ x : Plane, inverse w₀ R X 0 x = x

theorem flow_properties {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) : Conclusion w₀ R X := by
  let U : ℝ := (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀
  let A : ℝ := 1 + 2 * U
  let C : ℝ := (28 * Real.pi + 8) * RegularizedEuler.initialNorm w₀
  have hU : 0 ≤ U := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hbasic : 2 * U ≤ A := by dsimp [A]; linarith
  have hC : 0 ≤ C := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hp := RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX
  have hF : ContinuousOn (Function.uncurry (field w₀ R X)) (Icc (0 : ℝ) 1 ×ˢ univ) := hp.2.1
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖field w₀ R X t x‖ ≤ U := hp.2.2.1
  have hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖field w₀ R X t x - field w₀ R X t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖ :=
    hp.2.2.2 A hA1
  have hsmooth n := approximate_isC1FieldOn h1 (hX n)
  have htrace n (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (x : Plane) :=
    trace_approximateDerivative h1 n R (X n) t x
  have hspeedn n := (hX n).speed
  have hmodn n := (hX n).osgood A hA1
  have hflow := OsgoodFlowLimit.isInvertibleRegularLagrangianFlow hU hA hC (by rfl)
    hF hsmooth htrace hspeed hspeedn hmod hmodn hp.1
  have hmaps := OsgoodFlowLimit.tendstoUniformlyOn_twoTimeFlow hU hA hC (by rfl)
    hF hsmooth hspeed hspeedn hmod hmodn hp.1
  have hj := Osgood.continuous_forward_inverse hU hA hC (by rfl) hF hspeed hmod
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hid n {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :=
    OsgoodFlowLimit.twoTimeFlow_eq_flowOn hU hA hC hbasic (hsmooth n) (hspeedn n) (hmodn n) hs ht x
  refine ⟨hflow, hj.1, hj.2, ?_, ?_, ?_, ?_, ?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hmaps) ε hε] with n hn p hp
    have h := hn (p.1, 0, p.2) ⟨hp.1, hz, mem_univ _⟩
    rw [hid n hz hp.1 p.2] at h
    exact h
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hmaps) ε hε] with n hn p hp
    have h := hn (0, p.1, p.2) ⟨hz, hp.1, mem_univ _⟩
    rw [hid n hp.1 hz p.2] at h
    exact h
  · intro t ht x
    have h := Osgood.twoTimeFlow_displacement hU hA hC hbasic hF hspeed hmod ht hz x
    have h' : ‖inverse w₀ R X t x - x‖ ≤ U * t := by
      simpa only [inverse, OsgoodFlowLimit.inverse, zero_sub, abs_neg, abs_of_nonneg ht.1] using h
    exact h'.trans (mul_le_of_le_one_right hU ht.2)
  · intro n t ht x
    have h := Osgood.twoTimeFlow_displacement hU hA hC hbasic
      (hsmooth n).continuousOn (hspeedn n) (hmodn n) ht hz x
    rw [hid n ht hz x] at h
    have h' : ‖RegularizedEuler.inverse n R w₀ (X n) t x - x‖ ≤ U * t := by
      simpa only [RegularizedEuler.inverse, SmoothRegularFlow.inverse,
        zero_sub, abs_neg, abs_of_nonneg ht.1] using h
    exact h'.trans (mul_le_of_le_one_right hU ht.2)
  · exact fun x => Osgood.twoTimeFlow_diag hU hA hC hbasic hF hspeed hmod hz x

theorem exists_limit_regularFlow {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane),
        (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧ Conclusion w₀ R X := by
  obtain ⟨R, hR, hsupport, X, hX⟩ := RegularizedEuler.exists_regularized_sequence h1 hTop hc
  exact ⟨R, hR, hsupport, X, hX, flow_properties h1 hTop hsupport hX⟩

end EulerLean.Euler.BoundedEulerFlow
