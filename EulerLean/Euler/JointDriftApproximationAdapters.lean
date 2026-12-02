import EulerLean.Euler.JointDriftSmoothing
import EulerLean.Euler.CanonicalWeakGradient
import EulerLean.Euler.JointDriftLocalL1
import EulerLean.Euler.BackwardFlowConvergence

/-!
# Actual weak spatial Jacobians and the local drift error of joint smoothing

Auxiliary adapters for the prescribed Sobolev-flow construction cited in source
Lemma6.4, printed65–66. Compact test products are integrable before integration
by parts, and actual cylinder errors are integrable before product Fubini.
The original bounded measurable drift and the same joint kernel are retained.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.SmoothSpatialWeakJacobian
open Set Filter MeasureTheory JointDriftSmoothing
open scoped ENNReal Topology

private theorem of_contDiff {v : Plane → Plane}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    CanonicalWeakGradient.IsWeakJacobian v (fderiv ℝ v) := by
  intro ψ hψ hcψ w
  have hDv := (hv.continuous_fderiv (by simp)).clm_apply (continuous_const (y := w))
  have hDψ := (hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := w))
  have hi₁ : Integrable (fun x : Plane => fderiv ℝ ψ x w • v x) volume :=
    (hDψ.smul hv.continuous).integrable_of_hasCompactSupport (hcψ.fderiv_apply ℝ w).smul_right
  have hi₂ : Integrable (fun x : Plane => ψ x • fderiv ℝ v x w) volume :=
    (hψ.continuous.smul hDv).integrable_of_hasCompactSupport hcψ.smul_right
  have hi₀ : Integrable (fun x : Plane => ψ x • v x) volume :=
    (hψ.continuous.smul hv.continuous).integrable_of_hasCompactSupport hcψ.smul_right
  exact ⟨hi₂, hi₁, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)⟩

theorem same_kernel_weak_jacobian {u : ℝ → Plane → Plane} {U : ℝ}
    (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U) :
    ∀ (n : ℕ) (t : ℝ), CanonicalWeakGradient.IsWeakJacobian
      (fun x : Plane => smoothed u n (t, x))
      (fderiv ℝ (fun x : Plane => smoothed u n (t, x))) := by
  have hs := JointDriftSmoothing.joint_smoothing hU hu hspeed
  intro n t
  apply of_contDiff
  exact ((hs.2.1 n).2.2.2.2.2.2.1).comp
    (contDiff_const.prodMk contDiff_id)

end EulerLean.Euler.SmoothSpatialWeakJacobian

namespace EulerLean.Euler.JointDriftLocalError
open Set Filter MeasureTheory JointDriftSmoothing
open scoped ENNReal Topology

theorem local_error_convergence {u : ℝ → Plane → Plane} {U : ℝ}
    (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U) (R : ℝ) :
    (∀ n : ℕ, Integrable (fun z : ℝ × Plane => ‖smoothed u n z - u z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod
        (volume.restrict (Metric.ball (0 : Plane) R)))) ∧
    Tendsto (fun n : ℕ => BackwardFlowConvergence.localError 1 R
      (fun t x => smoothed u n (t, x)) u) atTop (𝓝 0) := by
  have h := JointDriftLocalL1.local_l1_convergence hU hu hspeed R
  have hI (n : ℕ) : Integrable
      (fun z : ℝ × Plane => ‖smoothed u n z - u z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod
        (volume.restrict (Metric.ball (0 : Plane) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ Plane]
    exact h.1 n
  have he (n : ℕ) : BackwardFlowConvergence.localError 1 R
      (fun t x => smoothed u n (t, x)) u =
      ∫ z in Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R,
        ‖smoothed u n z - u z.1 z.2‖ := by
    rw [BackwardFlowConvergence.localError, ← integral_prod _ (hI n),
      Measure.prod_restrict, ← Measure.volume_eq_prod ℝ Plane]
  exact ⟨hI, h.2.congr' (Eventually.of_forall fun n => (he n).symm)⟩

end EulerLean.Euler.JointDriftLocalError
