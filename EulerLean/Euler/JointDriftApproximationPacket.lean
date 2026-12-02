import EulerLean.Euler.JointDriftSmoothFlow
import EulerLean.Euler.JointDriftApproximationAdapters
import EulerLean.Euler.JointDriftMixedGradient
import EulerLean.Euler.CanonicalLocalTimeCompactness
import EulerLean.Euler.IntervalFlow

/-! Original-data approximation inputs for the SAME joint smoothing.
Auxiliary to source Lemma 6.4, printed65–66. This is not a limiting RLF. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointDriftApproximationPacket
open Set Filter MeasureTheory ContinuousLinearMap JointDriftSmoothing PDE.Analysis.ODE
open scoped ENNReal NNReal Topology Convolution

theorem approximation_data {u : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane} {U q : ℝ}
    (hU : 0 ≤ U) (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U)
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hWeakLp : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hdiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun z : Plane => fderiv ℝ ψ z (u t z)) volume ∧
          (∫ z : Plane, fderiv ℝ ψ z (u t z)) = 0) :
    let un : ℕ → ℝ → Plane → Plane := fun n t x => smoothed u n (t, x)
    let Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane := fun n t x =>
      fderiv ℝ (fun y : Plane => un n t y) x
    let Xn : ℕ → ℝ → Plane → Plane := fun n => SmoothRegularFlow.forward (un n)
    let Yn : ℕ → ℝ → Plane → Plane := fun n => SmoothRegularFlow.inverse (un n)
    let K : ℝ := ∫ t in Icc (0 : ℝ) 1, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal
    (∀ n, Flow.IsInvertibleRegularLagrangianFlowOn 1 (un n) (Xn n) (Yn n)) ∧
    (∀ n, AEStronglyMeasurable (Function.uncurry (un n))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume)) ∧
    (∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume)) ∧
    (∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t)) ∧
    (∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      MemLp (Jn n t) (ENNReal.ofReal q) volume) ∧
    (∀ n, Integrable (fun t => (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1))) ∧
    (∀ n, (∫ t in Icc 0 1, (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K) ∧
    (∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖un n z.1 z.2‖ ≤ U) ∧
    (∀ R > 0, ∀ n, Integrable (fun z : ℝ × Plane => ‖un n z.1 z.2 - u z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod
        (volume.restrict (Metric.ball (0 : Plane) R)))) ∧
    (∀ R > 0, Tendsto (fun n => BackwardFlowConvergence.localError 1 R (un n) u)
      atTop (𝓝 0)) ∧
    ∀ (n : ℕ) (x : Plane),
      Continuous (fun t : CanonicalLocalTimeCompactness.Time => Yn n t x) := by
  dsimp only
  have hSmooth := JointDriftSmoothing.joint_smoothing hU hu hspeed
  have hDerivative := JointDriftWeakJacobian.joint_spatial_fderiv hU hq hu hspeed hJm hWeakLp hNI
  have hFlow := JointDriftSmoothFlow.smoothed_regular_flow hU hu hspeed hdiv
  have hWeak := SmoothSpatialWeakJacobian.same_kernel_weak_jacobian hU hu hspeed
  have hMixed := JointDriftMixedGradient.joint_spatial_mixed_bound hU hq hu hspeed hJm hWeakLp hNI
  have hMeasure :
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ≤
        (volume : Measure Spacetime) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hFlow n).2.2.2.2.2.1.on_unit
  · intro n
    exact ((hSmooth.2.1 n).2.2.2.2.2.2.1).continuous.aestronglyMeasurable.mono_measure hMeasure
  · intro n
    have hKernel := hSmooth.2.1 n
    have hConvolution : Continuous
        (JointDriftSmoothing.kernel n ⋆[lsmul ℝ ℝ, volume]
          JointDriftWeakJacobian.extendedJacobian J) :=
      hKernel.2.1.continuous_convolution_left
        (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (lsmul ℝ ℝ) hKernel.1.continuous hDerivative.2.2.2.2.1
    have hEq : Function.uncurry
        (fun t x => fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x) =
        (JointDriftSmoothing.kernel n ⋆[lsmul ℝ ℝ, volume]
          JointDriftWeakJacobian.extendedJacobian J) :=
      funext fun z => (hDerivative.2.2.2.2.2 n z.1 z.2).2.2
    rw [hEq]
    exact hConvolution.aestronglyMeasurable.mono_measure hMeasure
  · intro n
    exact Eventually.of_forall (hWeak n)
  · intro n
    exact ae_restrict_of_ae (hMixed n).1
  · intro n
    exact (hMixed n).2.1.restrict
  · intro n
    exact (setIntegral_le_integral (hMixed n).2.1
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).trans (hMixed n).2.2
  · intro n
    exact Eventually.of_forall fun z => ((hSmooth.2.1 n).2.2.2.2.2.2.2 z).2
  · intro R _
    exact (JointDriftLocalError.local_error_convergence hU hu hspeed R).1
  · intro R _
    exact (JointDriftLocalError.local_error_convergence hU hu hspeed R).2
  · intro n x
    exact (hFlow n).2.2.2.2.2.2.1.comp (continuous_id.prodMk continuous_const)

end EulerLean.Euler.JointDriftApproximationPacket
