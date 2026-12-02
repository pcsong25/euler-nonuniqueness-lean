import EulerLean.Foundation.KernelIntegrability
import EulerLean.Euler.Definition
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Actual existence of the normalized canonical convolution

Source: equation (1.1), p. 3, and the near/far kernel splitting in Lemma 6.2,
pp. 63–64, arXiv:2610.40553v1.

For a real datum in `L¹ ∩ L³`, the actual integral against `kernel (x-y)` is
absolutely integrable at every point `x`. Near `x`, the kernel is proved to belong
to `L^(3/2)` and Hölder applies. Away from `x`, its norm is at most one and `L¹`
suffices. No local kernel-integrability or convolution-existence hypothesis is added.

This is a well-definedness result, not an Euler existence, regularity, divergence,
or compactness theorem.
-/

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal

/-- The genuine singular kernel is locally `L^(3/2)` in two dimensions. -/
theorem memLp_kernel_ball_three_halves (r : ℝ) :
    MemLp kernel ((3 : ℝ≥0∞) / 2) ((volume : Measure Plane).restrict (Metric.ball 0 r)) := by
  apply (integrable_norm_rpow_iff measurable_kernel.aestronglyMeasurable.restrict
    (by norm_num : (3 : ℝ≥0∞) / 2 ≠ 0)
    (ENNReal.div_ne_top (by norm_num) (by norm_num) : (3 : ℝ≥0∞) / 2 ≠ ⊤)).mp
  simpa only [IntegrableOn, ENNReal.toReal_div, ENNReal.toReal_ofNat] using
    integrableOn_norm_kernel_rpow (s := (3 : ℝ) / 2) (by norm_num) r

/-- Real `L¹ ∩ L³` vorticity gives an absolutely integrable Biot–Savart integrand
at every point of the whole plane. -/
theorem integrable_vorticity_smul_kernel {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hω3 : MemLp ω 3 volume) (x : Plane) :
    Integrable (fun y : Plane ↦ ω y • kernel (x - y)) volume := by
  let S : Set Plane := (fun y : Plane ↦ x - y) ⁻¹' Metric.ball 0 1
  have hS : MeasurableSet S :=
    (measurable_const.sub measurable_id) Metric.isOpen_ball.measurableSet
  have htranslation : MeasurePreserving (fun y : Plane ↦ x - y)
      ((volume : Measure Plane).restrict S)
      ((volume : Measure Plane).restrict (Metric.ball 0 1)) :=
    ((volume : Measure Plane).measurePreserving_sub_left x).restrict_preimage
      Metric.isOpen_ball.measurableSet
  have hkernel_near : MemLp (fun y : Plane ↦ kernel (x - y)) ((3 : ℝ≥0∞) / 2)
      ((volume : Measure Plane).restrict S) :=
    (memLp_kernel_ball_three_halves 1).comp_measurePreserving htranslation
  have hnear : IntegrableOn (fun y : Plane ↦ ω y • kernel (x - y)) S volume := by
    have : ENNReal.HolderTriple (3 : ℝ≥0∞) (3 / 2) 1 := by
      constructor
      rw [ENNReal.inv_div (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0)), inv_one]
      calc
        (3 : ℝ≥0∞)⁻¹ + 2 / 3 = (1 + 2) * (3 : ℝ≥0∞)⁻¹ := by
          simp only [div_eq_mul_inv, add_mul, one_mul]
        _ = 3 * (3 : ℝ≥0∞)⁻¹ := by norm_num
        _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    apply memLp_one_iff_integrable.mp
    exact hkernel_near.smul (hω3.restrict S)
  have hkernel_far_measurable : AEStronglyMeasurable (fun y : Plane ↦ kernel (x - y))
      ((volume : Measure Plane).restrict Sᶜ) :=
    (measurable_kernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict
  have hfar_bound : ∀ᵐ y ∂((volume : Measure Plane).restrict Sᶜ), ‖kernel (x - y)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hS.compl] with y hy
    apply norm_kernel_le_one_of_one_le
    apply le_of_not_gt
    intro hnorm
    exact hy (by simpa only [S, mem_preimage, Metric.mem_ball, dist_zero_right] using hnorm)
  have hω_far : Integrable ω ((volume : Measure Plane).restrict Sᶜ) :=
    (memLp_one_iff_integrable.mp hω1).integrableOn
  have hfar : IntegrableOn (fun y : Plane ↦ ω y • kernel (x - y)) Sᶜ volume :=
    hω_far.smul_bdd 1 hkernel_far_measurable hfar_bound
  simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar

/-- The actual canonical velocity with the manuscript's normalized kernel. -/
noncomputable def canonicalVelocity (ω : Plane → ℝ) (x : Plane) : Plane :=
  ∫ y : Plane, ω y • kernel (x - y)

/-- Every-time `L¹ ∩ L³` hypotheses make this actual convolution satisfy the
canonical-velocity interface, with pointwise integrability stronger than its a.e. requirement. -/
theorem isCanonicalVelocity_of_memLp_one_three {ω : ℝ → Plane → ℝ}
    (hω1 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (hω3 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 3 volume) :
    IsCanonicalVelocity ω (fun t ↦ canonicalVelocity (ω t)) := by
  intro t ht
  exact Filter.Eventually.of_forall fun x ↦
    ⟨integrable_vorticity_smul_kernel (hω1 t ht) (hω3 t ht) x, rfl⟩

end EulerLean.Euler
