import EulerLean.Euler.KernelGradientCancellation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Actual Hörmander bound for the physical kernel derivative

Source: the Calderón–Zygmund prerequisites used in Lemma6.2 (PDF p.64)
and the prescribed-exterior patch uniqueness argument (PDF pp.86–87).
For K(x)=x^perp/|x|^2, the exact anti-linear derivative coefficient gives
|DK(x-h)-DK(x)| <= 10|h|/|x|^3 when |x|>2|h|. The constant10 comes from
actual inverse-square algebra, rather than a segment derivative bound.

Genuine one-dimensional inverse-power integrability precedes the actual
2D exterior polar integral 2*pi/S. Domination then proves true operator
and norm L1 membership BEFORE the uniform Hörmander integral bound10*pi.
The zero translation is treated first, without dividing by its norm.
Every actual derivative is identified only at its genuine nonzero argument.

This is a classical off-origin kernel estimate, not a singular-integral
operator boundedness or physical distributional-gradient identification.
The full distributional DK retains its pi*J*delta_0 contribution. General
weak-(1,1), finite-q interpolation/duality with linear large-q growth, and
uniform L3 pressure are still separate proof obligations. No such bound
or analytic conclusion is supplied as a hypothesis here.
-/

noncomputable section
namespace EulerLean.KernelHormander
open Set Filter MeasureTheory Measure KernelGradient
open scoped ENNReal Topology

theorem integral_norm_inv_cube_exterior {S : ℝ} (hS : 0 < S) :
    IntegrableOn (fun x : Plane => (‖x‖ ^ 3)⁻¹) {x | S < ‖x‖} volume ∧
      (∫ x : Plane in {x | S < ‖x‖}, (‖x‖ ^ 3)⁻¹) = 2 * Real.pi / S := by
  let f : ℝ → ℝ := (Ioi S).indicator (fun r => (r ^ 3)⁻¹)
  have hf : Measurable f := (measurable_id.pow_const (3 : ℕ)).inv.indicator measurableSet_Ioi
  have hradeq : (fun r : ℝ => r * f r) = (Ioi S).indicator (fun r => r ^ (-2 : ℝ)) := by
    funext r
    by_cases hr : S < r
    · simp only [f, indicator_of_mem (show r ∈ Ioi S from hr)]
      rw [Real.rpow_neg (by linarith : 0 ≤ r)]
      norm_num
      field_simp
    · simp only [f, indicator_of_notMem (show r ∉ Ioi S from hr), mul_zero]
  have hradint : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi S) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hS
  have hi : Integrable (fun r : ℝ => r * f r) volume := by
    rw [hradeq]
    exact hradint.integrable_indicator measurableSet_Ioi
  have hplane : Integrable (fun x : Plane => f ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure Plane)).mpr
    simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using hi.integrableOn
  have hset : MeasurableSet {x : Plane | S < ‖x‖} := measurable_norm measurableSet_Ioi
  have heq : (fun x : Plane => f ‖x‖) =
      {x : Plane | S < ‖x‖}.indicator (fun x => (‖x‖ ^ 3)⁻¹) := by
    funext x
    by_cases hx : S < ‖x‖ <;> simp only [f, indicator, mem_Ioi, mem_ofPred_eq, hx, ↓reduceIte]
  have hint : IntegrableOn (fun x : Plane => (‖x‖ ^ 3)⁻¹) {x | S < ‖x‖} volume := by
    rw [heq] at hplane
    exact (integrable_indicator_iff hset).mp hplane
  refine ⟨hint, ?_⟩
  have hpolar := Euler.integral_radial_complex hf hplane
  rw [heq, integral_indicator hset, hradeq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (show Ioi S ⊆ Ioi (0 : ℝ) from fun _ hr => hS.trans hr)] at hpolar
  rw [hpolar, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hS]
  norm_num only [show (-2 : ℝ) + 1 = -1 by norm_num]
  rw [Real.rpow_neg hS.le]
  norm_num
  ring

theorem gradient_sub_exact {x h : Plane} (hx : x ≠ 0) (hxh : x - h ≠ 0) :
    gradient (x - h) - gradient x =
      antiLinear (-Complex.I * star h * (2 * star x - star h) /
        ((star x - star h) ^ 2 * (star x) ^ 2)) := by
  rw [gradient, gradient, ← antiLinear_sub]
  congr 1
  rw [star_sub]
  have hx0 := star_ne_zero.mpr hx
  have hxh0 : star x - star h ≠ 0 := by simpa only [← star_sub] using star_ne_zero.mpr hxh
  field_simp
  ring

theorem norm_gradient_sub_le {x h : Plane} (hx : 2 * ‖h‖ < ‖x‖) :
    ‖gradient (x - h) - gradient x‖ ≤ 10 * ‖h‖ / ‖x‖ ^ 3 := by
  have hxpos : 0 < ‖x‖ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg h)).trans_lt hx
  have hdist : ‖x‖ / 2 ≤ ‖x - h‖ := by linarith [norm_sub_norm_le x h]
  have hxhpos : 0 < ‖x - h‖ := (half_pos hxpos).trans_le hdist
  rw [gradient_sub_exact (norm_pos_iff.mp hxpos) (norm_pos_iff.mp hxhpos), norm_antiLinear]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_pow, norm_star]
  have hnum : ‖2 * star x - star h‖ ≤ (5 / 2 : ℝ) * ‖x‖ := by
    have hb := norm_sub_le (2 * star x) (star h)
    norm_num only [norm_mul, norm_star, Complex.norm_ofNat] at hb
    linarith
  have hden : (‖x‖ / 2) ^ 2 * ‖x‖ ^ 2 ≤ ‖star x - star h‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← star_sub, norm_star]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hxpos).le hdist 2) (sq_nonneg ‖x‖)
  calc
    _ ≤ (‖h‖ * ((5 / 2 : ℝ) * ‖x‖)) / ((‖x‖ / 2) ^ 2 * ‖x‖ ^ 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (norm_nonneg h))
        (by positivity) hden
    _ = 10 * ‖h‖ / ‖x‖ ^ 3 := by field_simp; ring

theorem exterior_nonzero {x h : Plane} (hx : 2 * ‖h‖ < ‖x‖) :
    x ≠ 0 ∧ x - h ≠ 0 := by
  have hxpos : 0 < ‖x‖ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg h)).trans_lt hx
  have hdist : ‖x‖ / 2 ≤ ‖x - h‖ := by linarith [norm_sub_norm_le x h]
  exact ⟨norm_pos_iff.mp hxpos, norm_pos_iff.mp ((half_pos hxpos).trans_le hdist)⟩

theorem norm_fderiv_sub_le {x h : Plane} (hx : 2 * ‖h‖ < ‖x‖) :
    ‖fderiv ℝ kernel (x - h) - fderiv ℝ kernel x‖ ≤ 10 * ‖h‖ / ‖x‖ ^ 3 := by
  rw [fderiv_kernel (exterior_nonzero hx).2, fderiv_kernel (exterior_nonzero hx).1]
  exact norm_gradient_sub_le hx

theorem integrable_and_integral_fderiv_sub_le (h : Plane) :
    IntegrableOn (fun x : Plane => fderiv ℝ kernel (x - h) - fderiv ℝ kernel x)
      {x | 2 * ‖h‖ < ‖x‖} volume ∧
    IntegrableOn (fun x : Plane => ‖fderiv ℝ kernel (x - h) - fderiv ℝ kernel x‖)
      {x | 2 * ‖h‖ < ‖x‖} volume ∧
    (∫ x : Plane in {x | 2 * ‖h‖ < ‖x‖},
      ‖fderiv ℝ kernel (x - h) - fderiv ℝ kernel x‖) ≤ 10 * Real.pi := by
  by_cases hh : h = 0
  · subst h
    simp only [sub_zero, sub_self, norm_zero, integral_zero]
    exact ⟨integrableOn_zero, integrableOn_zero, by positivity⟩
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hS : 0 < 2 * ‖h‖ := by positivity
  have hset : MeasurableSet {x : Plane | 2 * ‖h‖ < ‖x‖} := measurable_norm measurableSet_Ioi
  have hrad := integral_norm_inv_cube_exterior hS
  have hmajor : IntegrableOn (fun x : Plane => (10 * ‖h‖) * (‖x‖ ^ 3)⁻¹)
      {x | 2 * ‖h‖ < ‖x‖} volume := hrad.1.const_mul _
  have hm : AEStronglyMeasurable (fun x : Plane => gradient (x - h) - gradient x)
      ((volume : Measure Plane).restrict {x | 2 * ‖h‖ < ‖x‖}) :=
    (((KernelGradientCancellation.measurable_gradient.comp (measurable_id.sub_const h)).sub
      KernelGradientCancellation.measurable_gradient).aestronglyMeasurable).restrict
  have hop : IntegrableOn (fun x : Plane => gradient (x - h) - gradient x)
      {x | 2 * ‖h‖ < ‖x‖} volume := by
    apply hmajor.mono' hm
    filter_upwards [ae_restrict_mem hset] with x hx
    simpa only [div_eq_mul_inv] using norm_gradient_sub_le hx
  have heq : (fun x : Plane => fderiv ℝ kernel (x - h) - fderiv ℝ kernel x) =ᵐ[
      (volume : Measure Plane).restrict {x | 2 * ‖h‖ < ‖x‖}]
      (fun x : Plane => gradient (x - h) - gradient x) := by
    filter_upwards [ae_restrict_mem hset] with x hx
    rw [fderiv_kernel (exterior_nonzero hx).2, fderiv_kernel (exterior_nonzero hx).1]
  have hactual := hop.congr heq.symm
  refine ⟨hactual, hactual.norm, ?_⟩
  calc
    _ ≤ ∫ x : Plane in {x | 2 * ‖h‖ < ‖x‖}, (10 * ‖h‖) * (‖x‖ ^ 3)⁻¹ := by
      apply integral_mono_ae hactual.norm hmajor
      filter_upwards [ae_restrict_mem hset] with x hx
      simpa only [div_eq_mul_inv] using norm_fderiv_sub_le hx
    _ = (10 * ‖h‖) * (2 * Real.pi / (2 * ‖h‖)) := by
      rw [integral_const_mul, hrad.2]
    _ = 10 * Real.pi := by field_simp [hhpos.ne']

end EulerLean.KernelHormander
