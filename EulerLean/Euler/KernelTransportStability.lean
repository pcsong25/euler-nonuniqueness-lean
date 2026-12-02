import EulerLean.Euler.LagrangianKernel
import EulerLean.Euler.FlowWeakTransport

/-!
# Absolute kernel estimates in genuine measure-preserving label coordinates

The local singular and critical annulus bounds are pulled through actual
measure-preserving maps, with the unchanged initial density bound. These
are prerequisites for stability of the nonlinear label interaction; that
stability conclusion is not assumed or asserted in this file.
-/

noncomputable section

namespace EulerLean.Euler.KernelTransportStability

open Set Filter MeasureTheory
open scoped ENNReal

theorem weighted_comp_integrable_and_le {F : Plane → Plane}
    (hF : MeasurePreserving F volume volume) {w : Plane → ℝ}
    (hw : MemLp w ⊤ volume) {g : Plane → ℝ} (hg : Integrable g volume)
    (hg0 : ∀ x, 0 ≤ g x) :
    Integrable (fun a : Plane => ‖w a‖ * g (F a)) volume ∧
      (∫ a : Plane, ‖w a‖ * g (F a)) ≤
        (eLpNorm w ⊤ volume).toReal * ∫ x : Plane, g x := by
  let C : ℝ := (eLpNorm w ⊤ volume).toReal
  have hgF := hF.integrable_comp_of_integrable hg
  have hbound : (fun a : Plane => ‖w a‖ * g (F a)) ≤ᵐ[volume]
      (fun a => C * g (F a)) := by
    filter_upwards [norm_ae_le_eLpNorm_top_toReal hw] with a ha
    exact mul_le_mul_of_nonneg_right ha (hg0 _)
  have hI : Integrable (fun a : Plane => ‖w a‖ * g (F a)) volume := by
    apply (hgF.const_mul C).mono'
      (hw.aestronglyMeasurable.norm.mul hgF.aestronglyMeasurable)
    filter_upwards [hbound] with a ha
    change ‖‖w a‖ * g (F a)‖ ≤ C * g (F a)
    simpa only [norm_mul, norm_norm, Real.norm_of_nonneg (hg0 _)] using ha
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ a : Plane, C * g (F a) := integral_mono_ae hI (hgF.const_mul C) hbound
    _ = _ := by
      rw [integral_const_mul, integral_comp_measurePreserving hF hg.aestronglyMeasurable]

theorem weighted_kernel_ball_comp {F : Plane → Plane}
    (hF : MeasurePreserving F volume volume) {w : Plane → ℝ}
    (hw : MemLp w ⊤ volume) (x : Plane) {R : ℝ} (hR : 0 < R) :
    Integrable (fun a : Plane => ‖w a‖ *
      (Metric.ball x R).indicator (fun z => ‖kernel (x - z)‖) (F a)) volume ∧
      (∫ a : Plane, ‖w a‖ *
        (Metric.ball x R).indicator (fun z => ‖kernel (x - z)‖) (F a)) ≤
        (eLpNorm w ⊤ volume).toReal * (2 * Real.pi * R) := by
  have hk := integral_norm_kernel_sub_ball x hR
  have h := weighted_comp_integrable_and_le hF hw
    (hk.1.integrable_indicator Metric.isOpen_ball.measurableSet)
    (fun z => indicator_nonneg (fun z _ => norm_nonneg _) z)
  simpa only [integral_indicator Metric.isOpen_ball.measurableSet, hk.2] using h

theorem weighted_kernel_annulus_comp {F : Plane → Plane}
    (hF : MeasurePreserving F volume volume) {w : Plane → ℝ}
    (hw : MemLp w ⊤ volume) (x : Plane) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    Integrable (fun a : Plane => ‖w a‖ *
      {z : Plane | r < ‖x - z‖ ∧ ‖x - z‖ < R}.indicator
        (fun z => (‖x - z‖ ^ 2)⁻¹) (F a)) volume ∧
      (∫ a : Plane, ‖w a‖ *
        {z : Plane | r < ‖x - z‖ ∧ ‖x - z‖ < R}.indicator
          (fun z => (‖x - z‖ ^ 2)⁻¹) (F a)) ≤
        (eLpNorm w ⊤ volume).toReal * (2 * Real.pi * Real.log (R / r)) := by
  have hA : MeasurableSet {z : Plane | r < ‖x - z‖ ∧ ‖x - z‖ < R} :=
    ((continuous_const.sub continuous_id).norm.isOpen_preimage (Ioo r R) isOpen_Ioo).measurableSet
  have hk := integral_norm_sub_inv_sq_annulus x hr hrR
  have h := weighted_comp_integrable_and_le hF hw (hk.1.integrable_indicator hA)
    (fun z => indicator_nonneg (fun z _ => inv_nonneg.mpr (sq_nonneg _)) z)
  simpa only [integral_indicator hA, hk.2] using h

end EulerLean.Euler.KernelTransportStability
