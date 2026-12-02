import EulerLean.Foundation.KernelGradient
import EulerLean.Euler.KernelRadialBounds
import Mathlib.Analysis.Complex.Isometry

/-!
# Genuine annular cancellation of the physical kernel derivative

The actual real derivative of K is anti-linear and changes sign under a
quarter turn. Its norm is genuinely integrable on annuli away from zero;
rotation-invariance of Lebesgue measure therefore proves zero average.
This is a kernel prerequisite, not an Lq singular-integral boundedness claim.
-/

noncomputable section

namespace EulerLean.KernelGradientCancellation

open Set MeasureTheory KernelGradient

theorem continuous_antiLinear : Continuous antiLinear := by
  have h : LipschitzWith 1 antiLinear := lipschitzWith_iff_norm_sub_le.mpr fun a b => by
    rw [← antiLinear_sub, norm_antiLinear]
    norm_num
  exact h.continuous

theorem measurable_gradient : Measurable gradient :=
  continuous_antiLinear.measurable.comp
    (measurable_const.div (Complex.continuous_conj.measurable.pow_const 2))

theorem gradient_quarter_turn (x : Plane) : gradient (Complex.I * x) = -gradient x := by
  ext v
  simp only [gradient, antiLinear_apply, star_mul, Complex.star_def,
    Complex.conj_I, mul_pow, neg_sq, Complex.I_sq, mul_neg_one,
    div_neg, neg_div, neg_apply]
  ring

theorem integrableOn_gradient_annulus {r R : ℝ} (hr : 0 < r) :
    IntegrableOn gradient {x : Plane | r < ‖x‖ ∧ ‖x‖ < R} volume := by
  apply (Euler.integrableOn_norm_inv_sq_annulus (R := R) hr).mono'
    measurable_gradient.aestronglyMeasurable.restrict
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_gradient, inv_pow]

private def quarterTurn : Plane ≃ₗᵢ[ℝ] Plane :=
  rotation ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

theorem integral_gradient_annulus_eq_zero {r R : ℝ} (hr : 0 < r) :
    (∫ x : Plane in {x | r < ‖x‖ ∧ ‖x‖ < R}, gradient x) = 0 := by
  let A : Set Plane := {x | r < ‖x‖ ∧ ‖x‖ < R}
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
  have hpre : quarterTurn ⁻¹' A = A := by
    ext x
    simp only [mem_preimage, A, mem_ofPred_eq, LinearIsometryEquiv.norm_map]
  have hmp : MeasurePreserving quarterTurn ((volume : Measure Plane).restrict A)
      ((volume : Measure Plane).restrict A) := by
    simpa only [hpre] using quarterTurn.measurePreserving.restrict_preimage hA
  have hmap : AEStronglyMeasurable gradient
      (Measure.map quarterTurn ((volume : Measure Plane).restrict A)) := by
    rw [hmp.map_eq]
    exact (integrableOn_gradient_annulus hr).aestronglyMeasurable
  have hchange := (integral_map hmp.measurable.aemeasurable hmap).symm
  rw [hmp.map_eq] at hchange
  have hneg : (∫ x in A, gradient (quarterTurn x)) = -(∫ x in A, gradient x) := by
    change (∫ x in A, gradient (Complex.I * x)) = _
    simp_rw [gradient_quarter_turn]
    exact integral_neg _
  have heq : (∫ x in A, gradient x) = -(∫ x in A, gradient x) := hchange.symm.trans hneg
  have htwo : (2 : ℝ) • (∫ x in A, gradient x) = 0 := by
    calc
      _ = (∫ x in A, gradient x) + ∫ x in A, gradient x := two_smul _ _
      _ = -(∫ x in A, gradient x) + ∫ x in A, gradient x :=
        congrArg (fun T : Plane →L[ℝ] Plane => T + ∫ x in A, gradient x) heq
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- This cancellation concerns the actual Fréchet derivative of the physical
kernel on every annulus away from its singularity. Integrability precedes
the asserted integral identity. -/
theorem integrable_and_integral_fderiv_kernel_annulus_eq_zero {r R : ℝ} (hr : 0 < r) :
    IntegrableOn (fderiv ℝ kernel) {x : Plane | r < ‖x‖ ∧ ‖x‖ < R} volume ∧
      (∫ x : Plane in {x | r < ‖x‖ ∧ ‖x‖ < R}, fderiv ℝ kernel x) = 0 := by
  have heq : fderiv ℝ kernel =ᵐ[(volume : Measure Plane).restrict
      {x : Plane | r < ‖x‖ ∧ ‖x‖ < R}] gradient := by
    apply (ae_restrict_mem (measurable_norm measurableSet_Ioo)).mono
    intro x hx
    exact fderiv_kernel (norm_pos_iff.mp (hr.trans hx.1))
  exact ⟨(integrableOn_gradient_annulus hr).congr heq.symm,
    (integral_congr_ae heq).trans (integral_gradient_annulus_eq_zero hr)⟩

end EulerLean.KernelGradientCancellation
