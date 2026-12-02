import EulerLean.Euler.CompactLabelTransport
import EulerLean.Euler.LagrangianStability
import EulerLean.Euler.BanachOsgoodStability

/-!
# Genuine nonlinear Osgood uniqueness of compact-label configurations

Two actual complete-Banach configuration curves have the same initial state.
Their genuine derivatives agree, at every label, with the singular whole-plane
Lagrangian velocities of the same real L1/L-infinity datum. True whole-plane
measure-preserving inverse pairs and actual label agreement derive the nonlinear
comparison. Only labels with nonzero datum enter the weighted map gap.

Actual individual speeds and Banach FTC bound the full configuration separation.
Small separations use the proved singular integral comparison; large separations
use the actual speed bound. The genuine derivative inequality then implies zero
separation by Osgood. No stability recurrence or uniqueness conclusion is assumed.

The Banach derivatives, their time integrability, and their actual velocity
identities remain honest hypotheses. This module neither constructs those curves
nor asserts the full source Euler uniqueness or existence theorem.
-/

noncomputable section

namespace EulerLean.Euler.NonlinearOsgoodUniqueness

open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

/-- Zero perturbation of the proved Banach threshold gives actual zero
uniqueness. Its integral inequality is derived by the imported genuine FTC
theorem, rather than supplied as a hypothesis. -/
theorem eq_zero_of_derivative_le_osgood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f v : ℝ → E} {T A C : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hA : 0 < A) (hC : 0 ≤ C) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt f (v t) t)
    (hvint : IntervalIntegrable v volume 0 T)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ A)
    (hvbound : ∀ t ∈ Icc (0 : ℝ) T, ‖v t‖ ≤ C * Osgood.osgoodModulus A ‖f t‖) :
    ∀ t ∈ Icc (0 : ℝ) T, f t = 0 := by
  intro t ht
  apply norm_eq_zero.mp
  by_contra hn
  have hp : 0 < ‖f t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  obtain ⟨η, hη, hthreshold⟩ := Osgood.Banach.exists_curve_threshold (E := E) hA hC (half_pos hp)
  have hsmall := hthreshold (δ := 0) hT hT1 le_rfl hf0 hderiv hvint hbound
    (fun s hs ↦ by simpa only [zero_add] using hvbound s hs) hη.le t ht
  linarith

/-- A genuine complete-Banach derivative and its actual integrability give
the displacement estimate by FTC, including both physical endpoints. -/
theorem norm_displacement_le_of_derivative_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f v : ℝ → E} {U : ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (v t) t)
    (hvint : IntervalIntegrable v volume 0 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t - f 0‖ ≤ U * t := by
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2
  have hint := hvint.mono_set hsub
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩)) hint
  calc
    ‖f t - f 0‖ = ‖∫ s in 0..t, v s‖ := congrArg norm hFTC.symm
    _ ≤ ∫ s in 0..t, ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ _s in 0..t, U := intervalIntegral.integral_mono_on ht.1 hint.norm
      intervalIntegrable_const (fun s hs ↦ hbound s ⟨hs.1, hs.2.trans ht.2⟩)
    _ = U * t := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

def massNorm (w₀ : Plane → ℝ) : ℝ :=
  (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ ⊤ volume).toReal

def speedBound (w₀ : Plane → ℝ) : ℝ := (2 * Real.pi + 1) * massNorm w₀

def comparisonConstant (w₀ : Plane → ℝ) : ℝ :=
  1000 * (Real.pi + 1) * massNorm w₀ + 16 * speedBound w₀

theorem massNorm_nonneg (w₀ : Plane → ℝ) : 0 ≤ massNorm w₀ :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem speedBound_nonneg (w₀ : Plane → ℝ) : 0 ≤ speedBound w₀ :=
  mul_nonneg (by positivity) (massNorm_nonneg w₀)

theorem comparisonConstant_nonneg (w₀ : Plane → ℝ) : 0 ≤ comparisonConstant w₀ := by
  have hM := massNorm_nonneg w₀
  have hU := speedBound_nonneg w₀
  unfold comparisonConstant
  positivity

/-- Actual derivative evaluation by the singular label integral gives an
individual Banach speed. The integral's finiteness and bound are proved by
the genuine MP inverse theorem, without a future trajectory-speed hypothesis. -/
theorem norm_configuration_velocity_le {R : ℝ} {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {F Finv : Plane → Plane} (hF : Flow.IsAEMeasurePreservingInverse F Finv)
    {X V : C(Labels R, Plane)}
    (hV : ∀ c : Labels R, V c = LagrangianKernel.velocity w₀ F (X c)) :
    ‖V‖ ≤ speedBound w₀ := by
  apply (ContinuousMap.norm_le _ (speedBound_nonneg w₀)).mpr
  intro c
  rw [hV c]
  exact LagrangianKernel.norm_velocity_le hF h1 hTop le_rfl (X c)

/-- The actual configuration sup gap bounds the whole-plane map gap only
on the weighted support; no agreement outside that support is required. -/
theorem weighted_map_gap_of_label_agreement {R : ℝ} {w₀ : Plane → ℝ}
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall 0 R → w₀ a = 0)
    {F G : Plane → Plane} {X Y : C(Labels R, Plane)}
    (hX : ∀ c : Labels R, w₀ c ≠ 0 → X c = F c)
    (hY : ∀ c : Labels R, w₀ c ≠ 0 → Y c = G c) :
    ∀ᵐ a ∂(volume : Measure Plane), w₀ a ≠ 0 → ‖F a - G a‖ ≤ ‖X - Y‖ := by
  exact Eventually.of_forall fun a ha ↦ by
    have haR : a ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn ↦ ha (hsupport a hn)
    let c : Labels R := ⟨a, haR⟩
    simpa only [ContinuousMap.sub_apply, hX c ha, hY c ha] using (X - Y).norm_coe_le_norm c

/-- The true nonlinear derivative comparison is derived from actual singular
integrals. The separation range is explicit; later it is proved by Banach FTC. -/
theorem norm_configuration_velocity_sub_le_osgood {R : ℝ} {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall 0 R → w₀ a = 0)
    {F Finv G Ginv : Plane → Plane}
    (hF : Flow.IsAEMeasurePreservingInverse F Finv)
    (hG : Flow.IsAEMeasurePreservingInverse G Ginv)
    {X Y V W : C(Labels R, Plane)}
    (hX : ∀ c : Labels R, X c = F c) (hY : ∀ c : Labels R, Y c = G c)
    (hV : ∀ c : Labels R, V c = LagrangianKernel.velocity w₀ F (X c))
    (hW : ∀ c : Labels R, W c = LagrangianKernel.velocity w₀ G (Y c))
    {A : ℝ} (hA : 1 ≤ A) (hgap : ‖X - Y‖ ≤ A) :
    ‖V - W‖ ≤ comparisonConstant w₀ * Osgood.osgoodModulus A ‖X - Y‖ := by
  have hM := massNorm_nonneg w₀
  have hU := speedBound_nonneg w₀
  have hC := comparisonConstant_nonneg w₀
  have hφ := Osgood.osgoodModulus_nonneg (norm_nonneg _) hgap
  have hdom := Osgood.le_osgoodModulus (norm_nonneg _) hgap
  by_cases hsmall : ‖X - Y‖ ≤ 1 / 8
  · have hφone := Osgood.osgoodModulus_nonneg (norm_nonneg (X - Y))
      (show ‖X - Y‖ ≤ 1 by linarith)
    have hlocal : ‖V - W‖ ≤ 1000 * (Real.pi + 1) * massNorm w₀ *
        Osgood.osgoodModulus 1 ‖X - Y‖ := by
      apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) hφone)).mpr
      intro c
      simp only [ContinuousMap.sub_apply, hV c, hW c]
      exact LagrangianStability.norm_velocity_sub_le_osgood_nonneg hF hG h1 hTop
        (norm_nonneg _) hsmall ((X - Y).norm_coe_le_norm c)
        (weighted_map_gap_of_label_agreement hsupport (fun c _ ↦ hX c) (fun c _ ↦ hY c))
    apply hlocal.trans
    have hcoeff : 1000 * (Real.pi + 1) * massNorm w₀ ≤ comparisonConstant w₀ := by
      unfold comparisonConstant
      linarith
    exact mul_le_mul hcoeff
      (Osgood.osgoodModulus_le_osgoodModulus (by norm_num : (0 : ℝ) < 1) hA (norm_nonneg _)) hφone hC
  · have hbig : 1 / 8 ≤ ‖X - Y‖ := by linarith
    have hlarge : 2 * speedBound w₀ ≤ 16 * speedBound w₀ * ‖X - Y‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hbig (show 0 ≤ 16 * speedBound w₀ by positivity)]
    have hcoeff : 16 * speedBound w₀ ≤ comparisonConstant w₀ := by
      unfold comparisonConstant
      have : 0 ≤ 1000 * (Real.pi + 1) * massNorm w₀ := by positivity
      linarith
    calc
      ‖V - W‖ ≤ ‖V‖ + ‖W‖ := norm_sub_le _ _
      _ ≤ 2 * speedBound w₀ := by
        linarith [norm_configuration_velocity_le h1 hTop hF hV,
          norm_configuration_velocity_le h1 hTop hG hW]
      _ ≤ 16 * speedBound w₀ * ‖X - Y‖ := hlarge
      _ ≤ comparisonConstant w₀ * Osgood.osgoodModulus A ‖X - Y‖ :=
        mul_le_mul hcoeff hdom (norm_nonneg _) hC

/-- Genuine nonlinear uniqueness for the actual compact-label Banach curves.
Their derivatives and MP label representation are inputs; the stability
inequality, bounded separation, and zero difference are all conclusions. -/
theorem configurations_eq {R : ℝ} {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall 0 R → w₀ a = 0)
    {F Finv G Ginv : ℝ → Plane → Plane}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, Flow.IsAEMeasurePreservingInverse (F t) (Finv t))
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, Flow.IsAEMeasurePreservingInverse (G t) (Ginv t))
    {X Y V W : ℝ → C(Labels R, Plane)} (h0 : X 0 = Y 0)
    (hXd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt X (V t) t)
    (hYd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Y (W t) t)
    (hVi : IntervalIntegrable V volume 0 1) (hWi : IntervalIntegrable W volume 0 1)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R, X t c = F t c)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R, Y t c = G t c)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R,
      V t c = LagrangianKernel.velocity w₀ (F t) (X t c))
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R,
      W t c = LagrangianKernel.velocity w₀ (G t) (Y t c)) :
    ∀ t ∈ Icc (0 : ℝ) 1, X t = Y t := by
  let A : ℝ := max 1 (2 * speedBound w₀)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hVspeed : ∀ t ∈ Icc (0 : ℝ) 1, ‖V t‖ ≤ speedBound w₀ :=
    fun t ht ↦ norm_configuration_velocity_le h1 hTop (hF t ht) (hV t ht)
  have hWspeed : ∀ t ∈ Icc (0 : ℝ) 1, ‖W t‖ ≤ speedBound w₀ :=
    fun t ht ↦ norm_configuration_velocity_le h1 hTop (hG t ht) (hW t ht)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖X t - Y t‖ ≤ A := by
    intro t ht
    have hx := norm_displacement_le_of_derivative_bound hXd hVi hVspeed ht
    have hy := norm_displacement_le_of_derivative_bound hYd hWi hWspeed ht
    have heq : X t - Y t = (X t - X 0) - (Y t - Y 0) := by rw [h0]; abel
    rw [heq]
    exact ((norm_sub_le _ _).trans (by
      nlinarith [speedBound_nonneg w₀, ht.2])).trans (le_max_right _ _)
  have hzero := eq_zero_of_derivative_le_osgood (E := C(Labels R, Plane))
    (f := fun t ↦ X t - Y t) (v := fun t ↦ V t - W t)
    (by norm_num : (0 : ℝ) ≤ 1) le_rfl hA (comparisonConstant_nonneg w₀)
    (by simp only [h0, sub_self]) (fun t ht ↦ (hXd t ht).sub (hYd t ht))
    (hVi.sub hWi) hbound (fun t ht ↦
      norm_configuration_velocity_sub_le_osgood h1 hTop hsupport (hF t ht) (hG t ht)
        (hX t ht) (hY t ht) (hV t ht) (hW t ht) (le_max_left _ _) (hbound t ht))
  exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)

/-- Equal actual configurations on the support labels give equal actual
singular velocities at every whole-plane point. Zero-density labels are
removed inside the integral, without a map-agreement assumption there. -/
theorem velocities_eq_of_configuration_eq {R : ℝ} {w₀ : Plane → ℝ}
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall 0 R → w₀ a = 0)
    {F G : Plane → Plane} {X Y : C(Labels R, Plane)}
    (hX : ∀ c : Labels R, w₀ c ≠ 0 → X c = F c)
    (hY : ∀ c : Labels R, w₀ c ≠ 0 → Y c = G c) (hXY : X = Y) :
    LagrangianKernel.velocity w₀ F = LagrangianKernel.velocity w₀ G := by
  funext x
  unfold LagrangianKernel.velocity
  apply integral_congr_ae
  exact Eventually.of_forall fun a ↦ by
    change w₀ a • kernel (x - F a) = w₀ a • kernel (x - G a)
    by_cases ha : w₀ a = 0
    · simp only [ha, zero_smul]
    · have haR : a ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn ↦ ha (hsupport a hn)
      let c : Labels R := ⟨a, haR⟩
      have heq : F a = G a := (hX c ha).symm.trans
        ((congrArg (fun Z : C(Labels R, Plane) ↦ Z c) hXY).trans (hY c ha))
      rw [heq]

end EulerLean.Euler.NonlinearOsgoodUniqueness
