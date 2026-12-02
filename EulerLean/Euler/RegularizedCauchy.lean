import EulerLean.Euler.RegularizedEuler
import EulerLean.Euler.LagrangianStability
import EulerLean.Euler.BanachOsgoodStability

/-!
# Actual uniform Cauchy convergence of the regularized configurations

The finite-label configurations and whole-plane flows are constructed in
`RegularizedEuler`. Their true label agreement and initial support bound
give the weighted map gap needed by the singular nonlinear comparison.
The genuine kernel errors tend to zero. Actual Banach derivatives and
their integrability then give the Osgood Cauchy estimate, with one index
before both later indices and all physical times. No recurrence,
configuration convergence, or singular Euler existence is assumed.
-/

noncomputable section

namespace EulerLean.Euler.RegularizedCauchy

open Set Filter MeasureTheory CompactLabelTransport RegularizedEuler
open scoped ENNReal Topology

def speedBound (w₀ : Plane → ℝ) : ℝ := (2 * Real.pi + 1) * initialNorm w₀

def rangeBound (w₀ : Plane → ℝ) : ℝ := max 1 (2 * speedBound w₀)

def comparisonConstant (w₀ : Plane → ℝ) : ℝ :=
  1000 * (Real.pi + 1) * initialNorm w₀ + 16 * speedBound w₀

def kernelError (w₀ : Plane → ℝ) (n : ℕ) : ℝ :=
  ((28 * Real.pi + 8) * initialNorm w₀) *
    Osgood.osgoodModulus 1 (MollifierApproximation.radius n)

theorem speedBound_nonneg (w₀ : Plane → ℝ) : 0 ≤ speedBound w₀ :=
  mul_nonneg (by positivity) (initialNorm_nonneg w₀)

theorem comparisonConstant_nonneg (w₀ : Plane → ℝ) : 0 ≤ comparisonConstant w₀ := by
  unfold comparisonConstant
  have hM := initialNorm_nonneg w₀
  have hU := speedBound_nonneg w₀
  positivity

theorem kernelError_nonneg (w₀ : Plane → ℝ) (n : ℕ) : 0 ≤ kernelError w₀ n :=
  mul_nonneg (mul_nonneg (by positivity) (initialNorm_nonneg w₀))
    (Osgood.osgoodModulus_nonneg (MollifierApproximation.radius_pos n).le
      (MollifierApproximation.radius_le_one n))

theorem kernelError_tendsto_zero (w₀ : Plane → ℝ) :
    Tendsto (kernelError w₀) atTop (𝓝 0) :=
  MollifierApproximation.error_tendsto_zero ((28 * Real.pi + 8) * initialNorm w₀)

/-- The same actual initial configuration and speed give a genuine bounded
range for the difference curve, independently of the regularization indices. -/
theorem norm_configuration_sub_le {w₀ : Plane → ℝ} {hw₁ : MemLp w₀ 1 volume}
    {R : ℝ} {n m : ℕ} {X Y : ℝ → C(Labels R, Plane)}
    (hX : Conclusion w₀ hw₁ n R X) (hY : Conclusion w₀ hw₁ m R Y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖X t - Y t‖ ≤ 2 * speedBound w₀ := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hx := hX.configuration_displacement 0 hzero t ht
  have hy := hY.configuration_displacement 0 hzero t ht
  rw [sub_zero, abs_of_nonneg ht.1, hX.configuration_initial] at hx
  rw [sub_zero, abs_of_nonneg ht.1, hY.configuration_initial] at hy
  calc
    ‖X t - Y t‖ = ‖(X t - initialConfiguration R) - (Y t - initialConfiguration R)‖ := by
      congr 1
      abel
    _ ≤ ‖X t - initialConfiguration R‖ + ‖Y t - initialConfiguration R‖ := norm_sub_le _ _
    _ ≤ 2 * speedBound w₀ := by
      change ‖X t - initialConfiguration R‖ ≤ speedBound w₀ * t at hx
      change ‖Y t - initialConfiguration R‖ ≤ speedBound w₀ * t at hy
      nlinarith [speedBound_nonneg w₀, ht.2]

/-- Actual compact-label agreement derives the nonlinear weighted map gap;
the regularized errors are then added to the genuine singular comparison.
This local velocity estimate is conditional only on proved regularized
construction conclusions and an actual configuration norm gap. -/
theorem norm_velocity_sub_le_of_configuration_gap {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {n m : ℕ} {X Y : ℝ → C(Labels R, Plane)}
    (hX : Conclusion w₀ hw₁ n R X) (hY : Conclusion w₀ hw₁ m R Y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8)
    (hgap : ‖X t - Y t‖ ≤ δ) {x y : Plane} (hxy : ‖x - y‖ ≤ δ) :
    ‖velocity n R w₀ X t x - velocity m R w₀ Y t y‖ ≤
      kernelError w₀ n + kernelError w₀ m +
        1000 * (Real.pi + 1) * initialNorm w₀ * Osgood.osgoodModulus 1 δ := by
  have hiX := hX.regularFlow.inverse_at t ht
  have hiY := hY.regularFlow.inverse_at t ht
  have hfg : ∀ᵐ a ∂(volume : Measure Plane),
      w₀ a ≠ 0 → ‖forward n R w₀ X t a - forward m R w₀ Y t a‖ ≤ δ := by
    exact Eventually.of_forall fun a ha => by
      have haR : a ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => ha (hsupport a hn)
      let c : Labels R := ⟨a, haR⟩
      have hc := (X t - Y t).norm_coe_le_norm c
      rw [ContinuousMap.sub_apply, hX.label_agreement t ht c, hY.label_agreement t ht c] at hc
      exact hc.trans hgap
  have hsing := LagrangianStability.norm_velocity_sub_le_osgood_nonneg hiX hiY hw₁ hwTop
    hδ hδ8 hxy hfg
  have hcanX : LagrangianKernel.velocity w₀ (forward n R w₀ X t) x =
      canonicalVelocity (vorticity n R w₀ X t) x :=
    (LagrangianKernel.integrable_and_eq_canonical hiX hw₁ hwTop x).2
  have hcanY : LagrangianKernel.velocity w₀ (forward m R w₀ Y t) y =
      canonicalVelocity (vorticity m R w₀ Y t) y :=
    (LagrangianKernel.integrable_and_eq_canonical hiY hw₁ hwTop y).2
  rw [hcanX, hcanY] at hsing
  have heX := hX.canonical_error t ht x
  have heY := hY.canonical_error t ht y
  rw [norm_sub_rev] at heY
  calc
    _ = ‖(velocity n R w₀ X t x - canonicalVelocity (vorticity n R w₀ X t) x) +
        (canonicalVelocity (vorticity n R w₀ X t) x - canonicalVelocity (vorticity m R w₀ Y t) y) +
        (canonicalVelocity (vorticity m R w₀ Y t) y - velocity m R w₀ Y t y)‖ := by congr 1; abel
    _ ≤ ‖velocity n R w₀ X t x - canonicalVelocity (vorticity n R w₀ X t) x‖ +
        ‖canonicalVelocity (vorticity n R w₀ X t) x - canonicalVelocity (vorticity m R w₀ Y t) y‖ +
        ‖canonicalVelocity (vorticity m R w₀ Y t) y - velocity m R w₀ Y t y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by dsimp [kernelError, initialNorm] at *; linarith

/-- The actual Banach force difference obeys the perturbed Osgood bound.
For large configuration gaps the genuine individual speed bounds replace
the local singular splitting. -/
theorem norm_configurationForce_sub_le {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {n m : ℕ} {X Y : ℝ → C(Labels R, Plane)}
    (hX : Conclusion w₀ hw₁ n R X) (hY : Conclusion w₀ hw₁ m R Y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖configurationForce n R w₀ hw₁ (X t) - configurationForce m R w₀ hw₁ (Y t)‖ ≤
      kernelError w₀ n + kernelError w₀ m +
        comparisonConstant w₀ * Osgood.osgoodModulus (rangeBound w₀) ‖X t - Y t‖ := by
  have hU := speedBound_nonneg w₀
  have hM := initialNorm_nonneg w₀
  have hC := comparisonConstant_nonneg w₀
  have hrange : ‖X t - Y t‖ ≤ rangeBound w₀ :=
    (norm_configuration_sub_le hX hY ht).trans (le_max_right _ _)
  have hφ := Osgood.osgoodModulus_nonneg (norm_nonneg _) hrange
  have hdom := Osgood.le_osgoodModulus (norm_nonneg _) hrange
  by_cases hsmall : ‖X t - Y t‖ ≤ 1 / 8
  · have hφone := Osgood.osgoodModulus_nonneg (norm_nonneg (X t - Y t))
      (show ‖X t - Y t‖ ≤ 1 by linarith)
    have hbound : ‖configurationForce n R w₀ hw₁ (X t) - configurationForce m R w₀ hw₁ (Y t)‖ ≤
        kernelError w₀ n + kernelError w₀ m +
          1000 * (Real.pi + 1) * initialNorm w₀ * Osgood.osgoodModulus 1 ‖X t - Y t‖ := by
      apply (ContinuousMap.norm_le _ (add_nonneg
        (add_nonneg (kernelError_nonneg _ _) (kernelError_nonneg _ _))
        (mul_nonneg (by positivity) hφone))).mpr
      intro c
      change ‖velocity n R w₀ X t (X t c) - velocity m R w₀ Y t (Y t c)‖ ≤ _
      exact norm_velocity_sub_le_of_configuration_gap hw₁ hwTop hsupport hX hY ht
        (norm_nonneg _) hsmall le_rfl ((X t - Y t).norm_coe_le_norm c)
    apply hbound.trans
    apply add_le_add le_rfl
    have hcoeff : 1000 * (Real.pi + 1) * initialNorm w₀ ≤ comparisonConstant w₀ := by
      dsimp [comparisonConstant]
      linarith
    exact mul_le_mul hcoeff
      (Osgood.osgoodModulus_le_osgoodModulus (by norm_num : (0 : ℝ) < 1)
        (le_max_left _ _) (norm_nonneg _)) hφone hC
  · have hbig : 1 / 8 ≤ ‖X t - Y t‖ := by linarith
    have hlarge : 2 * speedBound w₀ ≤ 16 * speedBound w₀ * ‖X t - Y t‖ := by
      have hmul := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 16 * speedBound w₀ by positivity)
      nlinarith
    have hcoeff : 16 * speedBound w₀ ≤ comparisonConstant w₀ := by
      dsimp [comparisonConstant]
      have hnonneg : 0 ≤ 1000 * (Real.pi + 1) * initialNorm w₀ := by positivity
      linarith
    calc
      _ ≤ ‖configurationForce n R w₀ hw₁ (X t)‖ + ‖configurationForce m R w₀ hw₁ (Y t)‖ :=
        norm_sub_le _ _
      _ ≤ 2 * speedBound w₀ := by
        have hx := hX.configuration_speed t ht
        have hy := hY.configuration_speed t ht
        change ‖configurationForce n R w₀ hw₁ (X t)‖ ≤ speedBound w₀ at hx
        change ‖configurationForce m R w₀ hw₁ (Y t)‖ ≤ speedBound w₀ at hy
        linarith
      _ ≤ 16 * speedBound w₀ * ‖X t - Y t‖ := hlarge
      _ ≤ comparisonConstant w₀ * Osgood.osgoodModulus (rangeBound w₀) ‖X t - Y t‖ :=
        mul_le_mul hcoeff hdom (norm_nonneg _) hC
      _ ≤ _ := by linarith [kernelError_nonneg w₀ n, kernelError_nonneg w₀ m]

/-- Actual uniform-in-time Cauchy configurations. One index precedes both
later indices and every physical time; no convergence or recurrence is an
input. The displayed construction conclusions come from `RegularizedEuler`. -/
theorem uniform_configuration_cauchy {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)} (hX : ∀ n, Conclusion w₀ hw₁ n R (X n)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, ‖X n t - X m t‖ < ε := by
  intro ε hε
  have hA : 0 < rangeBound w₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨η, hη, hthreshold⟩ := Osgood.Banach.exists_curve_threshold (E := C(Labels R, Plane))
    hA (comparisonConstant_nonneg w₀) hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((kernelError_tendsto_zero w₀).eventually (gt_mem_nhds (half_pos hη)))
  refine ⟨N, ?_⟩
  intro n hn m hm t ht
  let f : ℝ → C(Labels R, Plane) := fun r => X n r - X m r
  let v : ℝ → C(Labels R, Plane) := fun r =>
    configurationForce n R w₀ hw₁ (X n r) - configurationForce m R w₀ hw₁ (X m r)
  have hf0 : f 0 = 0 := by dsimp [f]; rw [(hX n).configuration_initial, (hX m).configuration_initial, sub_self]
  have hderiv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt f (v r) r :=
    fun r hr => ((hX n).configuration_ode r hr).sub ((hX m).configuration_ode r hr)
  have hvint : IntervalIntegrable v volume 0 1 :=
    ((hX n).configuration_derivative_continuous.sub
      (hX m).configuration_derivative_continuous).intervalIntegrable 0 1
  have hbound : ∀ r ∈ Icc (0 : ℝ) 1, ‖f r‖ ≤ rangeBound w₀ :=
    fun r hr => (norm_configuration_sub_le (hX n) (hX m) hr).trans (le_max_right _ _)
  have hvbound : ∀ r ∈ Icc (0 : ℝ) 1, ‖v r‖ ≤ kernelError w₀ n + kernelError w₀ m +
      comparisonConstant w₀ * Osgood.osgoodModulus (rangeBound w₀) ‖f r‖ :=
    fun r hr => norm_configurationForce_sub_le hw₁ hwTop hsupport (hX n) (hX m) hr
  have hsmall : kernelError w₀ n + kernelError w₀ m ≤ η := by linarith [hN n hn, hN m hm]
  exact hthreshold (by norm_num) (by norm_num)
    (add_nonneg (kernelError_nonneg _ _) (kernelError_nonneg _ _)) hf0 hderiv hvint hbound hvbound hsmall t ht

/-- Actual existence of a Cauchy sequence on ONE label ball chosen before
all regularization indices, solely from the compact initial L¹ ∩ L∞ datum. -/
theorem exists_uniformly_cauchy_family {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane), (∀ n, Conclusion w₀ hw₁ n R (X n)) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, ‖X n t - X m t‖ < ε := by
  obtain ⟨R, hR, hsupp, X, hX⟩ := exists_regularized_sequence hw₁ hwTop hc
  exact ⟨R, hR, hsupp, X, hX, uniform_configuration_cauchy hw₁ hwTop hsupp hX⟩

end EulerLean.Euler.RegularizedCauchy
