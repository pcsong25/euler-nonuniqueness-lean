import EulerLean.Euler.KernelTransportStability

/-!
# Nonlinear comparison of the actual singular label velocities

Two genuinely invertible measure-preserving label maps are compared for the
same L¹ ∩ L∞ initial density. Both the target points and the images of labels
carrying nonzero density may differ. The actual singular integrals are
integrable before subtraction. Two near-pole balls, one critical annulus,
and an L¹ far majorant give the Osgood estimate. No convergence, trajectory,
or nonlinear Euler existence is an input or conclusion.
-/

noncomputable section

namespace EulerLean.Euler.LagrangianStability

open Set Filter MeasureTheory
open scoped ENNReal

/-- A nonnegative near-pole test, with the singular origin included. -/
def nearKernel (x : Plane) (r : ℝ) (z : Plane) : ℝ :=
  (Metric.ball x r).indicator (fun z => ‖kernel (x - z)‖) z

/-- The nonnegative critical inverse-square test on the open unit annulus. -/
def annulusKernel (x : Plane) (r : ℝ) (z : Plane) : ℝ :=
  {z : Plane | r < ‖x - z‖ ∧ ‖x - z‖ < 1}.indicator (fun z => (‖x - z‖ ^ 2)⁻¹) z

theorem nearKernel_nonneg (x : Plane) (r : ℝ) (z : Plane) : 0 ≤ nearKernel x r z :=
  indicator_nonneg (fun z _ => norm_nonneg (kernel (x - z))) z

theorem annulusKernel_nonneg (x : Plane) (r : ℝ) (z : Plane) : 0 ≤ annulusKernel x r z :=
  indicator_nonneg (fun z _ => inv_nonneg.mpr (sq_nonneg ‖x - z‖)) z

/-- The exact asymmetric kernel estimate accepts an upper bound on the
pole gap; equality of that gap with the comparison parameter is unnecessary. -/
theorem norm_kernel_sub_le_four_delta {a b : Plane} {δ : ℝ} (hδ : 0 < δ)
    (hab : ‖a - b‖ ≤ 2 * δ) (ha : 4 * δ ≤ ‖a‖) :
    ‖kernel a - kernel b‖ ≤ 4 * δ / ‖a‖ ^ 2 := by
  by_cases heq : a = b
  · simp only [heq, sub_self, norm_zero]
    positivity
  have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  apply (norm_kernel_sub_le_two_dist_div_norm_sq hd rfl (by linarith)).trans
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- An actual pointwise two-pole majorant. The cutoff boundaries are
covered: the near region is open, the annulus begins strictly below the
far-from-pole cutoff, and radius one belongs to the L¹ far region. -/
theorem kernel_difference_le_majorant {x y f g : Plane} {δ : ℝ} (hδ : 0 < δ)
    (hxy : ‖x - y‖ ≤ δ) (hfg : ‖f - g‖ ≤ δ) :
    ‖kernel (x - f) - kernel (y - g)‖ ≤
      nearKernel x (4 * δ) f + nearKernel y (6 * δ) g +
        4 * δ * annulusKernel x (2 * δ) f + 4 * δ := by
  have hpole : ‖(x - f) - (y - g)‖ ≤ 2 * δ := by
    calc
      ‖(x - f) - (y - g)‖ = ‖(x - y) - (f - g)‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖f - g‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  have hnf := nearKernel_nonneg x (4 * δ) f
  have hng := nearKernel_nonneg y (6 * δ) g
  have hna : 0 ≤ 4 * δ * annulusKernel x (2 * δ) f :=
    mul_nonneg (by positivity) (annulusKernel_nonneg _ _ _)
  by_cases hnear : ‖x - f‖ < 4 * δ
  · have hf : f ∈ Metric.ball x (4 * δ) := by
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hnear
    have htri : ‖y - g‖ ≤ 2 * δ + ‖x - f‖ := by
      calc
        ‖y - g‖ = ‖((y - g) - (x - f)) + (x - f)‖ := by congr 1; abel
        _ ≤ ‖(y - g) - (x - f)‖ + ‖x - f‖ := norm_add_le _ _
        _ ≤ 2 * δ + ‖x - f‖ := by rw [norm_sub_rev]; exact add_le_add hpole le_rfl
    have hg : g ∈ Metric.ball y (6 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      linarith
    rw [nearKernel, indicator_of_mem hf, nearKernel, indicator_of_mem hg]
    linarith [norm_sub_le (kernel (x - f)) (kernel (y - g))]
  · have haway : 4 * δ ≤ ‖x - f‖ := le_of_not_gt hnear
    have hK := norm_kernel_sub_le_four_delta hδ hpole haway
    by_cases hmid : ‖x - f‖ < 1
    · have hm : f ∈ {z : Plane | 2 * δ < ‖x - z‖ ∧ ‖x - z‖ < 1} :=
        ⟨by linarith, hmid⟩
      rw [annulusKernel, indicator_of_mem hm]
      rw [div_eq_mul_inv] at hK
      linarith
    · have hρ : 1 ≤ ‖x - f‖ := le_of_not_gt hmid
      have hρsq : 1 ≤ ‖x - f‖ ^ 2 := by nlinarith [sq_nonneg (‖x - f‖ - 1)]
      have hfar : ‖kernel (x - f) - kernel (y - g)‖ ≤ 4 * δ := by
        apply hK.trans
        simpa only [div_one] using div_le_div_of_nonneg_left (show 0 ≤ 4 * δ by positivity)
          (by norm_num : (0 : ℝ) < 1) hρsq
      linarith

/-- The genuine near/annulus/far comparison, before simplifying to an
Osgood modulus. The label gap is required only a.e. where the density is
nonzero. Both singular label integrals are integrable before subtraction. -/
theorem norm_velocity_sub_le_split {F Finv G Ginv : Plane → Plane}
    (hF : Flow.IsAEMeasurePreservingInverse F Finv)
    (hG : Flow.IsAEMeasurePreservingInverse G Ginv)
    {w : Plane → ℝ} (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume)
    {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {x y : Plane} (hxy : ‖x - y‖ ≤ δ)
    (hfg : ∀ᵐ a ∂(volume : Measure Plane), w a ≠ 0 → ‖F a - G a‖ ≤ δ) :
    ‖LagrangianKernel.velocity w F x - LagrangianKernel.velocity w G y‖ ≤
      20 * Real.pi * (eLpNorm w ⊤ volume).toReal * δ +
      8 * Real.pi * (eLpNorm w ⊤ volume).toReal * δ * Real.log (1 / (2 * δ)) +
      4 * (eLpNorm w 1 volume).toReal * δ := by
  let nF : Plane → ℝ := fun a => ‖w a‖ * nearKernel x (4 * δ) (F a)
  let nG : Plane → ℝ := fun a => ‖w a‖ * nearKernel y (6 * δ) (G a)
  let mF : Plane → ℝ := fun a => ‖w a‖ * annulusKernel x (2 * δ) (F a)
  have hNF := KernelTransportStability.weighted_kernel_ball_comp hF.measurePreserving hTop x
    (show 0 < 4 * δ by positivity)
  have hNG := KernelTransportStability.weighted_kernel_ball_comp hG.measurePreserving hTop y
    (show 0 < 6 * δ by positivity)
  have hMF := KernelTransportStability.weighted_kernel_annulus_comp hF.measurePreserving hTop x
    (show 0 < 2 * δ by positivity) (show 2 * δ < 1 by linarith)
  have hNFint : Integrable nF volume := hNF.1
  have hNGint : Integrable nG volume := hNG.1
  have hMFint : Integrable mF volume := hMF.1
  have hwint : Integrable (fun a => ‖w a‖) volume := (memLp_one_iff_integrable.mp h1).norm
  have hmajorant : Integrable (fun a => nF a + nG a + 4 * δ * mF a + 4 * δ * ‖w a‖) volume :=
    ((hNFint.add hNGint).add (hMFint.const_mul (4 * δ))).add (hwint.const_mul (4 * δ))
  have hbound : ∀ᵐ a ∂(volume : Measure Plane),
      ‖w a • (kernel (x - F a) - kernel (y - G a))‖ ≤
        nF a + nG a + 4 * δ * mF a + 4 * δ * ‖w a‖ := by
    filter_upwards [hfg] with a ha
    by_cases hwa : w a = 0
    · simp [hwa, nF, nG, mF]
    have h := kernel_difference_le_majorant hδ hxy (ha hwa)
    rw [norm_smul]
    calc
      ‖w a‖ * ‖kernel (x - F a) - kernel (y - G a)‖ ≤
          ‖w a‖ * (nearKernel x (4 * δ) (F a) + nearKernel y (6 * δ) (G a) +
            4 * δ * annulusKernel x (2 * δ) (F a) + 4 * δ) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by dsimp [nF, nG, mF]; ring
  have hiF := (LagrangianKernel.integrable_and_eq_canonical hF h1 hTop x).1
  have hiG := (LagrangianKernel.integrable_and_eq_canonical hG h1 hTop y).1
  have heq : LagrangianKernel.velocity w F x - LagrangianKernel.velocity w G y =
      ∫ a : Plane, w a • (kernel (x - F a) - kernel (y - G a)) := by
    rw [LagrangianKernel.velocity, LagrangianKernel.velocity, ← integral_sub hiF hiG]
    apply integral_congr_ae
    exact Eventually.of_forall fun a => (smul_sub (w a) _ _).symm
  rw [heq]
  calc
    _ ≤ ∫ a : Plane, nF a + nG a + 4 * δ * mF a + 4 * δ * ‖w a‖ :=
      norm_integral_le_of_norm_le hmajorant hbound
    _ = (∫ a : Plane, nF a) + (∫ a : Plane, nG a) +
        4 * δ * (∫ a : Plane, mF a) + 4 * δ * (∫ a : Plane, ‖w a‖) := by
      have hA := integral_add ((hNFint.add hNGint).add (hMFint.const_mul (4 * δ)))
        (hwint.const_mul (4 * δ))
      have hB := integral_add (hNFint.add hNGint) (hMFint.const_mul (4 * δ))
      have hC := integral_add hNFint hNGint
      simp only [Pi.add_apply] at hA hB hC
      rw [hA, hB, hC, integral_const_mul, integral_const_mul]
    _ ≤ (eLpNorm w ⊤ volume).toReal * (2 * Real.pi * (4 * δ)) +
        (eLpNorm w ⊤ volume).toReal * (2 * Real.pi * (6 * δ)) +
        4 * δ * ((eLpNorm w ⊤ volume).toReal * (2 * Real.pi * Real.log (1 / (2 * δ)))) +
        4 * δ * (∫ a : Plane, ‖w a‖) := by
      have hm : 4 * δ * (∫ a : Plane, mF a) ≤
          4 * δ * ((eLpNorm w ⊤ volume).toReal * (2 * Real.pi * Real.log (1 / (2 * δ)))) :=
        mul_le_mul_of_nonneg_left hMF.2 (show 0 ≤ 4 * δ by positivity)
      exact add_le_add (add_le_add (add_le_add hNF.2 hNG.2) hm) le_rfl
    _ = _ := by rw [integral_norm_vorticity_eq_eLpNorm_one_toReal h1]; ring

/-- The explicit integrated split is bounded by one universal Osgood
constant multiplying the true sum of the initial norms. -/
theorem split_bound_le_osgood {m₁ mTop δ : ℝ} (h₁ : 0 ≤ m₁) (hTop : 0 ≤ mTop)
    (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    20 * Real.pi * mTop * δ + 8 * Real.pi * mTop * δ * Real.log (1 / (2 * δ)) +
      4 * m₁ * δ ≤
      (1000 * (Real.pi + 1)) * (m₁ + mTop) * Osgood.osgoodModulus 1 δ := by
  have hδ1 : δ ≤ 1 := by linarith
  have hφ0 := Osgood.osgoodModulus_nonneg hδ.le hδ1
  have hδφ := Osgood.le_osgoodModulus hδ.le hδ1
  have hlog : Real.log (1 / (2 * δ)) ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by positivity)
    exact one_div_le_one_div_of_le hδ (by linarith)
  have hδlog : δ * Real.log (1 / (2 * δ)) ≤ Osgood.osgoodModulus 1 δ := by
    apply (mul_le_mul_of_nonneg_left hlog hδ.le).trans
    dsimp [Osgood.osgoodModulus]
    nlinarith
  have hcoeff : 28 * Real.pi * mTop + 4 * m₁ ≤
      (1000 * (Real.pi + 1)) * (m₁ + mTop) := by
    have hp : 28 * Real.pi ≤ 1000 * (Real.pi + 1) := by nlinarith [Real.pi_pos]
    have hfour : (4 : ℝ) ≤ 1000 * (Real.pi + 1) := by nlinarith [Real.pi_pos]
    calc
      _ ≤ (1000 * (Real.pi + 1)) * mTop + (1000 * (Real.pi + 1)) * m₁ :=
        add_le_add (mul_le_mul_of_nonneg_right hp hTop) (mul_le_mul_of_nonneg_right hfour h₁)
      _ = _ := by ring
  calc
    _ = 20 * Real.pi * mTop * δ + 8 * Real.pi * mTop * (δ * Real.log (1 / (2 * δ))) +
        4 * m₁ * δ := by ring
    _ ≤ 20 * Real.pi * mTop * Osgood.osgoodModulus 1 δ +
        8 * Real.pi * mTop * Osgood.osgoodModulus 1 δ + 4 * m₁ * Osgood.osgoodModulus 1 δ :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hδφ (by positivity))
        (mul_le_mul_of_nonneg_left hδlog (by positivity)))
        (mul_le_mul_of_nonneg_left hδφ (by positivity))
    _ = (28 * Real.pi * mTop + 4 * m₁) * Osgood.osgoodModulus 1 δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hφ0

/-- Genuine nonlinear singular-label stability, allowing both target and
label displacement. The density norms are the actual finite initial L¹ and
L∞ norms. The comparison parameter is positive and at most one eighth. -/
theorem norm_velocity_sub_le_osgood {F Finv G Ginv : Plane → Plane}
    (hF : Flow.IsAEMeasurePreservingInverse F Finv)
    (hG : Flow.IsAEMeasurePreservingInverse G Ginv)
    {w : Plane → ℝ} (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume)
    {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {x y : Plane} (hxy : ‖x - y‖ ≤ δ)
    (hfg : ∀ᵐ a ∂(volume : Measure Plane), w a ≠ 0 → ‖F a - G a‖ ≤ δ) :
    ‖LagrangianKernel.velocity w F x - LagrangianKernel.velocity w G y‖ ≤
      (1000 * (Real.pi + 1)) *
        ((eLpNorm w 1 volume).toReal + (eLpNorm w ⊤ volume).toReal) * Osgood.osgoodModulus 1 δ := by
  exact (norm_velocity_sub_le_split hF hG h1 hTop hδ hδ8 hxy hfg).trans
    (split_bound_le_osgood ENNReal.toReal_nonneg ENNReal.toReal_nonneg hδ hδ8)

/-- The zero-gap case follows from actual a.e. equality of the weighted
integrands, so the comparison also holds for a nonnegative parameter. -/
theorem norm_velocity_sub_le_osgood_nonneg {F Finv G Ginv : Plane → Plane}
    (hF : Flow.IsAEMeasurePreservingInverse F Finv)
    (hG : Flow.IsAEMeasurePreservingInverse G Ginv)
    {w : Plane → ℝ} (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) {x y : Plane} (hxy : ‖x - y‖ ≤ δ)
    (hfg : ∀ᵐ a ∂(volume : Measure Plane), w a ≠ 0 → ‖F a - G a‖ ≤ δ) :
    ‖LagrangianKernel.velocity w F x - LagrangianKernel.velocity w G y‖ ≤
      (1000 * (Real.pi + 1)) *
        ((eLpNorm w 1 volume).toReal + (eLpNorm w ⊤ volume).toReal) * Osgood.osgoodModulus 1 δ := by
  rcases hδ.eq_or_lt with hzero | hpos
  · subst δ
    have hxyEq : x = y := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hxy (norm_nonneg _)))
    subst y
    have hvel : LagrangianKernel.velocity w F x = LagrangianKernel.velocity w G x := by
      unfold LagrangianKernel.velocity
      apply integral_congr_ae
      filter_upwards [hfg] with a ha
      by_cases hwa : w a = 0
      · simp only [hwa, zero_smul]
      · have heq : F a = G a :=
          sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ha hwa) (norm_nonneg _)))
        rw [heq]
    rw [hvel, sub_self, norm_zero, Osgood.osgoodModulus_zero, mul_zero]
  · exact norm_velocity_sub_le_osgood hF hG h1 hTop hpos hδ8 hxy hfg

/-- A fixed true initial norm bound supplies one comparison constant before
all maps, target points and nonnegative comparison parameters. -/
theorem norm_velocity_sub_le_osgood_of_norm_bound {F Finv G Ginv : Plane → Plane}
    (hF : Flow.IsAEMeasurePreservingInverse F Finv)
    (hG : Flow.IsAEMeasurePreservingInverse G Ginv)
    {w : Plane → ℝ} (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {M : ℝ}
    (hM : (eLpNorm w 1 volume).toReal + (eLpNorm w ⊤ volume).toReal ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) {x y : Plane} (hxy : ‖x - y‖ ≤ δ)
    (hfg : ∀ᵐ a ∂(volume : Measure Plane), w a ≠ 0 → ‖F a - G a‖ ≤ δ) :
    ‖LagrangianKernel.velocity w F x - LagrangianKernel.velocity w G y‖ ≤
      (1000 * (Real.pi + 1)) * M * Osgood.osgoodModulus 1 δ := by
  apply (norm_velocity_sub_le_osgood_nonneg hF hG h1 hTop hδ hδ8 hxy hfg).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity))
    (Osgood.osgoodModulus_nonneg hδ (by linarith))

end EulerLean.Euler.LagrangianStability
