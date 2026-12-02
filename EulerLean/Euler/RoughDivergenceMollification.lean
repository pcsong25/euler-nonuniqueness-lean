import EulerLean.Euler.ConvolutionDirectionalDerivative
import EulerLean.Euler.VelocityMollification

/-! Actual divergence preservation for a rough bounded spatial field.
Source: the generic Sobolev-flow approximation step in Lemma6.4, PDF65–66.
The compact smooth convolution kernel may have either sign. The original
field need not be continuous; its genuine weak-divergence test identity
and L-infinity membership supply every tested integral and derivative.
This leaf makes no assertion of rough regular-Lagrangian-flow existence. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.RoughDivergenceMollification
open Set MeasureTheory ContinuousLinearMap CompactConvolutionLp
open scoped ENNReal Topology Convolution

theorem trace_fderiv_convolve_eq_zero {u : Plane → Plane}
    (hu : MemLp u ⊤ volume)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun z : Plane => fderiv ℝ ψ z (u z)) volume ∧
        (∫ z : Plane, fderiv ℝ ψ z (u z)) = 0)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (convolve ρ u) x).toLinearMap = 0 := by
  have hI := ConvolutionDirectionalDerivative.integrable_derivative_integrand
    (p := ⊤) le_top hu hρ hc x
  have hTrace :
      LinearMap.trace ℝ Plane (fderiv ℝ (convolve ρ u) x).toLinearMap =
        ∫ y : Plane, fderiv ℝ ρ y (u (x - y)) := by
    rw [ConvolutionDirectionalDerivative.fderiv_convolve le_top hu hρ hc x,
      ← VelocityMollification.traceMap_eq]
    change VelocityMollification.traceMap (∫ y : Plane,
      (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y)
        (u (x - y))) = _
    rw [← VelocityMollification.traceMap.integral_comp_comm hI]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [VelocityMollification.traceMap_eq,
        VelocityMollification.trace_derivative_integrand]
  let ψ : Plane → ℝ := fun z => ρ (x - z)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hdψ (z : Plane) : fderiv ℝ ψ z = -(fderiv ℝ ρ (x - z)) := by
    have hd : HasFDerivAt ψ
        ((fderiv ℝ ρ (x - z)).comp (0 - ContinuousLinearMap.id ℝ Plane)) z :=
      (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    convert hd.fderiv using 1
    ext w
    simp
  have htest := (hdiv ψ hψ hcψ).2
  simp_rw [hdψ, neg_apply] at htest
  rw [integral_neg, neg_eq_zero] at htest
  rw [hTrace]
  calc
    (∫ y : Plane, fderiv ℝ ρ y (u (x - y))) =
        ∫ z : Plane, fderiv ℝ ρ (x - z) (u z) := by
      simpa only [sub_sub_self] using
        (integral_sub_left_eq_self (fun y : Plane => fderiv ℝ ρ y (u (x - y))) volume x).symm
    _ = 0 := htest

end EulerLean.Euler.RoughDivergenceMollification
