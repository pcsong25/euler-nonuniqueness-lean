import EulerLean.Patch.DiskDensity

/-!
# The actual disk maximizes radial decreasing linear observables

For a nonnegative unit-mass density bounded by the literal disk height,
the comparison follows from the sign of (μ−fη)(F−Fη). All weighted
integrabilities and both actual masses precede integral subtraction.
The radial order of the observable is an input to this linear lemma;
no nonlinear ball interaction or rearrangement inequality is asserted.
-/

noncomputable section

namespace EulerLean.Patch.DiskBathtub

open Set Filter MeasureTheory
open scoped ENNReal

theorem integral_le_disk {η : ℝ} (hη : 0 < η) {μ F : Plane → ℝ}
    (hμ1 : MemLp μ 1 volume)
    (hμpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hμbound : ∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hF : AEStronglyMeasurable F volume) {B : ℝ} (hB : ∀ x : Plane, ‖F x‖ ≤ B)
    (horder : ∀ x y : Plane, ‖x‖ ≤ ‖y‖ → F y ≤ F x) :
    Integrable (fun x => μ x * F x) volume ∧
      Integrable (fun x => DiskDensity.density η x * F x) volume ∧
      (∫ x : Plane, μ x * F x) ≤ ∫ x : Plane, DiskDensity.density η x * F x := by
  have hμint := memLp_one_iff_integrable.mp hμ1
  have hdint := DiskDensity.integrable_density η
  have hμF : Integrable (fun x => μ x * F x) volume :=
    hμint.smul_bdd B hF (Eventually.of_forall hB)
  have hdF : Integrable (fun x => DiskDensity.density η x * F x) volume :=
    hdint.smul_bdd B hF (Eventually.of_forall hB)
  let z : Plane := (η : ℂ)
  have hz : ‖z‖ = η := by simp [z, Real.norm_of_nonneg hη.le]
  have hpoint : ∀ᵐ x ∂(volume : Measure Plane),
      μ x * F x - DiskDensity.density η x * F x ≤
        F z * (μ x - DiskDensity.density η x) := by
    filter_upwards [hμpos, hμbound] with x hx hb
    have hprod : (μ x - DiskDensity.density η x) * (F x - F z) ≤ 0 := by
      by_cases hin : x ∈ Metric.ball (0 : Plane) η
      · rw [DiskDensity.density_of_mem hin]
        have hxnorm : ‖x‖ ≤ η := by
          exact (show ‖x‖ < η by simpa only [Metric.mem_ball, dist_zero_right] using hin).le
        have hFx : 0 ≤ F x - F z := sub_nonneg.mpr (horder x z (hxnorm.trans_eq hz.symm))
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hFx
      · rw [DiskDensity.density_of_notMem hin, sub_zero]
        have hxnorm : η ≤ ‖x‖ := by
          simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hin
        exact mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (horder z x (hz.trans_le hxnorm)))
    nlinarith
  have hi := integral_mono_ae (hμF.sub hdF)
    ((hμint.sub hdint).const_mul (F z)) hpoint
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hμF hdF, integral_const_mul, integral_sub hμint hdint,
    hmass, DiskDensity.integral_density hη, sub_self, mul_zero] at hi
  exact ⟨hμF, hdF, sub_nonpos.mp hi⟩

end EulerLean.Patch.DiskBathtub
