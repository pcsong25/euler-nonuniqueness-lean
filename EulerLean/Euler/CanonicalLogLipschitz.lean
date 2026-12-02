import EulerLean.Euler.KernelRadialBounds
import EulerLean.Euler.CanonicalBounds

/-!
# Bounded-vorticity estimates for the actual canonical convolution

Source: the actual Yudovich kernel input in Lemma 6.2, PDF p. 64,
arXiv:2610.40553v1. The vorticity is real, and the kernel has no `1/(2π)` factor.
These are analytic consequences for actual integrals, not an Euler existence theorem.
-/

namespace EulerLean.Euler

open MeasureTheory Measure Set
open scoped ENNReal

/-- Finite essential-supremum membership supplies an actual a.e. bound by its
real norm. Finiteness is used before taking `toReal`. -/
theorem norm_ae_le_eLpNorm_top_toReal {ω : Plane → ℝ} (hω : MemLp ω ⊤ volume) :
    ∀ᵐ y ∂(volume : Measure Plane), ‖ω y‖ ≤ (eLpNorm ω ⊤ volume).toReal := by
  have hfinite : eLpNormEssSup ω volume ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hω.eLpNorm_ne_top
  filter_upwards [enorm_ae_le_eLpNormEssSup ω volume] with y hy
  have h := ENNReal.toReal_mono hfinite hy
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h
  simpa only [eLpNorm_exponent_top] using h

/-- The actual `L¹` norm is the integral of the norm of the given representative. -/
theorem integral_norm_vorticity_eq_eLpNorm_one_toReal {ω : Plane → ℝ}
    (hω : MemLp ω 1 volume) : (∫ y : Plane, ‖ω y‖) = (eLpNorm ω 1 volume).toReal := by
  have h := eLpNorm_toReal_eq_integral_rpow (s := 1) (by norm_num)
    (by simpa only [ENNReal.ofReal_one] using hω)
  simpa using h.symm

/-- The actual subtraction map identifies the translated support ball and
preserves its restricted Lebesgue measure. -/
theorem measurePreserving_sub_left_restrict_ball (x : Plane) (R : ℝ) :
    MeasurePreserving (fun y : Plane ↦ x - y)
      ((volume : Measure Plane).restrict (Metric.ball x R))
      ((volume : Measure Plane).restrict (Metric.ball 0 R)) := by
  have hpre : (fun y : Plane ↦ x - y) ⁻¹' Metric.ball 0 R = Metric.ball x R := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, norm_sub_rev]
  simpa only [hpre] using ((volume : Measure Plane).measurePreserving_sub_left x).restrict_preimage
    (s := Metric.ball (0 : Plane) R) Metric.isOpen_ball.measurableSet

/-- Exact translated local kernel norm, with its integrability certificate. -/
theorem integral_norm_kernel_sub_ball (x : Plane) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : Plane ↦ ‖kernel (x - y)‖) (Metric.ball x R) volume ∧
      (∫ y in Metric.ball x R, ‖kernel (x - y)‖) = 2 * Real.pi * R := by
  have hmp := measurePreserving_sub_left_restrict_ball x R
  have hbase := integral_norm_kernel_ball hR
  have hmap : AEStronglyMeasurable (fun z : Plane ↦ ‖kernel z‖)
      (Measure.map (fun y : Plane ↦ x - y) ((volume : Measure Plane).restrict (Metric.ball x R))) := by
    simpa only [hmp.map_eq] using hbase.1.aestronglyMeasurable
  have hchange := integral_map hmp.measurable.aemeasurable hmap
  rw [hmp.map_eq] at hchange
  exact ⟨hmp.integrable_comp_of_integrable hbase.1, hchange.symm.trans hbase.2⟩

/-- `L¹ ∩ L∞` vorticity gives pointwise absolute convergence by the actual
near `L¹` kernel / `L∞` vorticity Hölder bound and far `L¹` domination. -/
theorem integrable_vorticity_smul_kernel_of_memLp_one_top
    {ω : Plane → ℝ} (hω₁ : MemLp ω 1 volume) (hωTop : MemLp ω ⊤ volume) (x : Plane) :
    Integrable (fun y : Plane ↦ ω y • kernel (x - y)) volume := by
  let S : Set Plane := Metric.ball x 1
  have hmp := measurePreserving_sub_left_restrict_ball x 1
  have hnearK : IntegrableOn (fun y : Plane ↦ kernel (x - y)) S volume :=
    hmp.integrable_comp_of_integrable (integrableOn_kernel_ball 1)
  have hnear : IntegrableOn (fun y : Plane ↦ ω y • kernel (x - y)) S volume :=
    hnearK.smul_of_top_right (hωTop.restrict S)
  have hfar : IntegrableOn (fun y : Plane ↦ ω y • kernel (x - y)) Sᶜ volume := by
    apply (memLp_one_iff_integrable.mp hω₁).integrableOn.smul_bdd 1
      (measurable_kernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy
    apply norm_kernel_le_one_of_one_le
    change 1 ≤ ‖x - y‖
    have hdist : 1 ≤ dist y x := le_of_not_gt hy
    simpa only [dist_eq_norm, norm_sub_rev] using hdist
  simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar

/-- A direct actual bounded-speed estimate for `L¹ ∩ L∞` data. -/
theorem norm_canonicalVelocity_le_one_top
    {ω : Plane → ℝ} (hω₁ : MemLp ω 1 volume) (hωTop : MemLp ω ⊤ volume) (x : Plane) :
    ‖canonicalVelocity ω x‖ ≤
      2 * Real.pi * (eLpNorm ω ⊤ volume).toReal + (eLpNorm ω 1 volume).toReal := by
  let S : Set Plane := Metric.ball x 1
  have hint := integrable_vorticity_smul_kernel_of_memLp_one_top hω₁ hωTop x
  have hωbound := norm_ae_le_eLpNorm_top_toReal hωTop
  have hωint := memLp_one_iff_integrable.mp hω₁
  have hnear : ‖∫ y in S, ω y • kernel (x - y)‖ ≤
      2 * Real.pi * (eLpNorm ω ⊤ volume).toReal := by
    have hK := integral_norm_kernel_sub_ball x (by norm_num : (0 : ℝ) < 1)
    calc
      _ ≤ ∫ y in S, (eLpNorm ω ⊤ volume).toReal * ‖kernel (x - y)‖ := by
        apply norm_integral_le_of_norm_le (hK.1.const_mul _)
        filter_upwards [hωbound.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
        simpa only [norm_smul] using mul_le_mul_of_nonneg_right hy (norm_nonneg (kernel (x - y)))
      _ = _ := by rw [integral_const_mul, hK.2]; ring
  have hfar : ‖∫ y in Sᶜ, ω y • kernel (x - y)‖ ≤ (eLpNorm ω 1 volume).toReal := by
    calc
      _ ≤ ∫ y in Sᶜ, ‖ω y‖ := by
        apply norm_integral_le_of_norm_le hωint.norm.integrableOn
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy
        have hK : ‖kernel (x - y)‖ ≤ 1 := by
          apply norm_kernel_le_one_of_one_le
          have hdist : 1 ≤ dist y x := le_of_not_gt hy
          simpa only [dist_eq_norm, norm_sub_rev] using hdist
        simpa only [norm_smul, mul_one] using mul_le_mul_of_nonneg_left hK (norm_nonneg (ω y))
      _ ≤ ∫ y : Plane, ‖ω y‖ := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hωint.norm
      _ = _ := integral_norm_vorticity_eq_eLpNorm_one_toReal hω₁
  unfold canonicalVelocity
  rw [← integral_add_compl Metric.isOpen_ball.measurableSet hint]
  exact (norm_add_le _ _).trans (add_le_add hnear hfar)

/-- The exact kernel difference gives the asymmetric far-from-pole bound used
in the middle region of the log-Lipschitz splitting. -/
theorem norm_kernel_sub_le_two_dist_div_norm_sq {a b : Plane} {d : ℝ}
    (hd : 0 < d) (hab : ‖a - b‖ = d) (ha : 2 * d ≤ ‖a‖) :
    ‖kernel a - kernel b‖ ≤ 2 * d / ‖a‖ ^ 2 := by
  have hapos : 0 < ‖a‖ := by linarith
  have htriangle : ‖a‖ ≤ d + ‖b‖ := by
    simpa only [sub_add_cancel, hab] using norm_add_le (a - b) b
  have hhalf : ‖a‖ / 2 ≤ ‖b‖ := by linarith
  have hbpos : 0 < ‖b‖ := by linarith
  rw [norm_kernel_sub (norm_pos_iff.mp hapos) (norm_pos_iff.mp hbpos), hab]
  apply (div_le_div_iff₀ (mul_pos hapos hbpos) (sq_pos_of_pos hapos)).mpr
  have hprod : ‖a‖ ^ 2 ≤ 2 * ‖a‖ * ‖b‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hhalf hapos.le]
  nlinarith [mul_le_mul_of_nonneg_left hprod hd.le]

/-- The actual critical annulus formula after translation of its pole. -/
theorem integral_norm_sub_inv_sq_annulus (x : Plane) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IntegrableOn (fun y : Plane ↦ (‖x - y‖ ^ 2)⁻¹)
      {y | r < ‖x - y‖ ∧ ‖x - y‖ < R} volume ∧
      (∫ y : Plane in {y | r < ‖x - y‖ ∧ ‖x - y‖ < R}, (‖x - y‖ ^ 2)⁻¹) =
        2 * Real.pi * Real.log (R / r) := by
  let A : Set Plane := {z | r < ‖z‖ ∧ ‖z‖ < R}
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
  have hmp := ((volume : Measure Plane).measurePreserving_sub_left x).restrict_preimage hA
  have hbase := integral_norm_inv_sq_annulus hr hrR
  have hmap : AEStronglyMeasurable (fun z : Plane ↦ (‖z‖ ^ 2)⁻¹)
      (Measure.map (fun y : Plane ↦ x - y) ((volume : Measure Plane).restrict
        ((fun y : Plane ↦ x - y) ⁻¹' A))) := by
    simpa only [hmp.map_eq] using hbase.1.aestronglyMeasurable
  have hchange := integral_map hmp.measurable.aemeasurable hmap
  rw [hmp.map_eq] at hchange
  exact ⟨hmp.integrable_comp_of_integrable hbase.1, hchange.symm.trans hbase.2⟩

/-- The near region contributes at most `10π d ‖ω‖∞`; the second pole is
controlled by its actual radius-`3d` ball. Both singularities are included. -/
theorem near_kernel_difference_integral_bound
    {ω : Plane → ℝ} (hωTop : MemLp ω ⊤ volume) {x x' : Plane} {d : ℝ}
    (hd : 0 < d) (hxx' : ‖x - x'‖ = d) :
    IntegrableOn (fun y : Plane ↦ ω y • (kernel (x - y) - kernel (x' - y)))
      (Metric.ball x (2 * d)) volume ∧
      ‖∫ y in Metric.ball x (2 * d), ω y • (kernel (x - y) - kernel (x' - y))‖ ≤
        10 * Real.pi * (eLpNorm ω ⊤ volume).toReal * d := by
  have hsubset : Metric.ball x (2 * d) ⊆ Metric.ball x' (3 * d) := by
    intro y hy
    have hdist : dist y x < 2 * d := hy
    have htriangle := dist_triangle y x x'
    rw [show dist x x' = d by simpa only [dist_eq_norm] using hxx'] at htriangle
    change dist y x' < 3 * d
    linarith
  have hKx := integral_norm_kernel_sub_ball x (show 0 < 2 * d by linarith)
  have hKx' := integral_norm_kernel_sub_ball x' (show 0 < 3 * d by linarith)
  have hmpx := measurePreserving_sub_left_restrict_ball x (2 * d)
  have hmpx' := measurePreserving_sub_left_restrict_ball x' (3 * d)
  have hkernelx : IntegrableOn (fun y : Plane ↦ kernel (x - y)) (Metric.ball x (2 * d)) volume :=
    hmpx.integrable_comp_of_integrable (integrableOn_kernel_ball _)
  have hkernelx'big : IntegrableOn (fun y : Plane ↦ kernel (x' - y)) (Metric.ball x' (3 * d)) volume :=
    hmpx'.integrable_comp_of_integrable (integrableOn_kernel_ball _)
  have hkernelx' : IntegrableOn (fun y : Plane ↦ kernel (x' - y)) (Metric.ball x (2 * d)) volume :=
    hkernelx'big.mono_set hsubset
  have hint : IntegrableOn (fun y : Plane ↦ ω y • (kernel (x - y) - kernel (x' - y)))
      (Metric.ball x (2 * d)) volume :=
    (hkernelx.sub hkernelx').smul_of_top_right (hωTop.restrict _)
  refine ⟨hint, ?_⟩
  have hωbound := norm_ae_le_eLpNorm_top_toReal hωTop
  calc
    _ ≤ ∫ y in Metric.ball x (2 * d), (eLpNorm ω ⊤ volume).toReal *
        (‖kernel (x - y)‖ + ‖kernel (x' - y)‖) := by
      apply norm_integral_le_of_norm_le ((hKx.1.add (hKx'.1.mono_set hsubset)).const_mul _)
      filter_upwards [hωbound.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
      rw [norm_smul]
      exact mul_le_mul hy (norm_sub_le _ _) (norm_nonneg _) ENNReal.toReal_nonneg
    _ = (eLpNorm ω ⊤ volume).toReal *
        ((∫ y in Metric.ball x (2 * d), ‖kernel (x - y)‖) +
          ∫ y in Metric.ball x (2 * d), ‖kernel (x' - y)‖) := by
      rw [integral_const_mul, integral_add hKx.1 (hKx'.1.mono_set hsubset)]
    _ ≤ (eLpNorm ω ⊤ volume).toReal *
        ((2 * Real.pi * (2 * d)) + (2 * Real.pi * (3 * d))) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      rw [hKx.2]
      apply add_le_add le_rfl
      exact (integral_mono_measure (Measure.restrict_mono hsubset le_rfl)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hKx'.1).trans_eq hKx'.2
    _ = _ := by ring

/-- The middle region is bounded by the actual inverse-square annulus integral.
It is enlarged from inner radius `2d` to `d`, so no circle-null-set shortcut is needed. -/
theorem middle_kernel_difference_integral_bound
    {ω : Plane → ℝ} (hωTop : MemLp ω ⊤ volume) {x x' : Plane} {d : ℝ}
    (hd : 0 < d) (hdhalf : d ≤ 1 / 2) (hxx' : ‖x - x'‖ = d) :
    IntegrableOn (fun y : Plane ↦ ω y • (kernel (x - y) - kernel (x' - y)))
      (Metric.ball x 1 \ Metric.ball x (2 * d)) volume ∧
      ‖∫ y in Metric.ball x 1 \ Metric.ball x (2 * d), ω y • (kernel (x - y) - kernel (x' - y))‖ ≤
        4 * Real.pi * (eLpNorm ω ⊤ volume).toReal * d * |Real.log d| := by
  let S : Set Plane := Metric.ball x 1 \ Metric.ball x (2 * d)
  let A : Set Plane := {y | d < ‖x - y‖ ∧ ‖x - y‖ < 1}
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hρ (y : Plane) (hy : y ∈ S) : 2 * d ≤ ‖x - y‖ ∧ ‖x - y‖ < 1 := by
    have hdist : 2 * d ≤ dist y x := le_of_not_gt hy.2
    constructor
    · simpa only [dist_eq_norm, norm_sub_rev] using hdist
    · simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.1
  have hsubset : S ⊆ A := fun y hy ↦ ⟨by linarith [(hρ y hy).1], (hρ y hy).2⟩
  have hAnn := integral_norm_sub_inv_sq_annulus x hd (show d < 1 by linarith)
  have hlocal : IntegrableOn (fun y : Plane ↦ (‖x - y‖ ^ 2)⁻¹) S volume := hAnn.1.mono_set hsubset
  have hmeas : AEStronglyMeasurable (fun y : Plane ↦ ω y • (kernel (x - y) - kernel (x' - y)))
      ((volume : Measure Plane).restrict S) := hωTop.aestronglyMeasurable.restrict.smul
    (((measurable_kernel.comp (measurable_const.sub measurable_id)).sub
      (measurable_kernel.comp (measurable_const.sub measurable_id))).aestronglyMeasurable.restrict)
  have hbound : ∀ᵐ y ∂((volume : Measure Plane).restrict S),
      ‖ω y • (kernel (x - y) - kernel (x' - y))‖ ≤
        (2 * d * (eLpNorm ω ⊤ volume).toReal) * (‖x - y‖ ^ 2)⁻¹ := by
    filter_upwards [(norm_ae_le_eLpNorm_top_toReal hωTop).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hS] with y hy hys
    have hab : ‖(x - y) - (x' - y)‖ = d := by
      rw [show (x - y) - (x' - y) = x - x' by abel]
      exact hxx'
    have hK := norm_kernel_sub_le_two_dist_div_norm_sq hd hab (hρ y hys).1
    rw [norm_smul]
    exact (mul_le_mul hy hK (norm_nonneg _) ENNReal.toReal_nonneg).trans_eq (by
      simp only [div_eq_mul_inv]; ring)
  have hdom := hlocal.const_mul (2 * d * (eLpNorm ω ⊤ volume).toReal)
  refine ⟨hdom.mono' hmeas hbound, ?_⟩
  calc
    _ ≤ ∫ y in S, (2 * d * (eLpNorm ω ⊤ volume).toReal) * (‖x - y‖ ^ 2)⁻¹ :=
      norm_integral_le_of_norm_le hdom hbound
    _ = (2 * d * (eLpNorm ω ⊤ volume).toReal) * ∫ y in S, (‖x - y‖ ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ (2 * d * (eLpNorm ω ⊤ volume).toReal) * (2 * Real.pi * Real.log (1 / d)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (integral_mono_measure (Measure.restrict_mono hsubset le_rfl)
        (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _)) hAnn.1).trans_eq hAnn.2
    _ = _ := by
      have hlog : Real.log (1 / d) = |Real.log d| := by
        rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hd.le (by linarith))]
      rw [hlog]
      ring

/-- The far region only uses the actual initial `L¹` norm and a genuine kernel
difference bound, independently of any spatial support or moment assumption. -/
theorem far_kernel_difference_integral_bound
    {ω : Plane → ℝ} (hω₁ : MemLp ω 1 volume) {x x' : Plane} {d : ℝ}
    (hd : 0 < d) (hdhalf : d ≤ 1 / 2) (hxx' : ‖x - x'‖ = d) :
    IntegrableOn (fun y : Plane ↦ ω y • (kernel (x - y) - kernel (x' - y)))
      (Metric.ball x 1)ᶜ volume ∧
      ‖∫ y in (Metric.ball x 1)ᶜ, ω y • (kernel (x - y) - kernel (x' - y))‖ ≤
        2 * d * (eLpNorm ω 1 volume).toReal := by
  let S : Set Plane := (Metric.ball x 1)ᶜ
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet.compl
  have hωint := memLp_one_iff_integrable.mp hω₁
  have hmeas : AEStronglyMeasurable (fun y : Plane ↦ ω y • (kernel (x - y) - kernel (x' - y)))
      ((volume : Measure Plane).restrict S) := hω₁.aestronglyMeasurable.restrict.smul
    (((measurable_kernel.comp (measurable_const.sub measurable_id)).sub
      (measurable_kernel.comp (measurable_const.sub measurable_id))).aestronglyMeasurable.restrict)
  have hbound : ∀ᵐ y ∂((volume : Measure Plane).restrict S),
      ‖ω y • (kernel (x - y) - kernel (x' - y))‖ ≤ (2 * d) * ‖ω y‖ := by
    filter_upwards [ae_restrict_mem hS] with y hy
    have hρ : 1 ≤ ‖x - y‖ := by
      have hdist : 1 ≤ dist y x := le_of_not_gt hy
      simpa only [dist_eq_norm, norm_sub_rev] using hdist
    have hab : ‖(x - y) - (x' - y)‖ = d := by
      rw [show (x - y) - (x' - y) = x - x' by abel]
      exact hxx'
    have hK := norm_kernel_sub_le_two_dist_div_norm_sq hd hab (show 2 * d ≤ ‖x - y‖ by linarith)
    have hρsq : 1 ≤ ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg (‖x - y‖ - 1)]
    have hfar : ‖kernel (x - y) - kernel (x' - y)‖ ≤ 2 * d := by
      apply hK.trans
      simpa only [div_one] using div_le_div_of_nonneg_left (show 0 ≤ 2 * d by linarith)
        (by norm_num : (0 : ℝ) < 1) hρsq
    rw [norm_smul, mul_comm (2 * d)]
    exact mul_le_mul_of_nonneg_left hfar (norm_nonneg _)
  have hdom : IntegrableOn (fun y : Plane ↦ (2 * d) * ‖ω y‖) S volume :=
    hωint.norm.integrableOn.const_mul _
  refine ⟨hdom.mono' hmeas hbound, ?_⟩
  calc
    _ ≤ ∫ y in S, (2 * d) * ‖ω y‖ := norm_integral_le_of_norm_le hdom hbound
    _ = (2 * d) * ∫ y in S, ‖ω y‖ := integral_const_mul _ _
    _ ≤ (2 * d) * ∫ y : Plane, ‖ω y‖ := mul_le_mul_of_nonneg_left
      (integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hωint.norm) (by linarith)
    _ = _ := by rw [integral_norm_vorticity_eq_eLpNorm_one_toReal hω₁]

/-- Subtracting actual absolutely convergent convolutions gives the actual
integral of the kernel difference. -/
theorem canonicalVelocity_sub_eq_integral_kernel_difference
    {ω : Plane → ℝ} (hω₁ : MemLp ω 1 volume) (hωTop : MemLp ω ⊤ volume) (x x' : Plane) :
    Integrable (fun y : Plane ↦ ω y • (kernel (x - y) - kernel (x' - y))) volume ∧
      canonicalVelocity ω x - canonicalVelocity ω x' =
        ∫ y : Plane, ω y • (kernel (x - y) - kernel (x' - y)) := by
  have hx := integrable_vorticity_smul_kernel_of_memLp_one_top hω₁ hωTop x
  have hx' := integrable_vorticity_smul_kernel_of_memLp_one_top hω₁ hωTop x'
  constructor
  · apply (hx.sub hx').congr
    filter_upwards [] with y
    exact (smul_sub (ω y) (kernel (x - y)) (kernel (x' - y))).symm
  · simpa only [canonicalVelocity, smul_sub] using (integral_sub hx hx').symm

/-- The actual whole-plane normalized kernel has the standard log-Lipschitz
modulus for real `L¹ ∩ L∞` vorticity. The same numerical constant is fixed before
the datum and the two points, and both zero-norm cases are included. -/
theorem norm_canonicalVelocity_sub_le_logLipschitz
    {ω : Plane → ℝ} (hω₁ : MemLp ω 1 volume) (hωTop : MemLp ω ⊤ volume)
    {x x' : Plane} (hd : 0 < ‖x - x'‖) (hdhalf : ‖x - x'‖ ≤ 1 / 2) :
    ‖canonicalVelocity ω x - canonicalVelocity ω x'‖ ≤
      (20 * Real.pi + 4) * ((eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal) *
        ‖x - x'‖ * (1 + |Real.log ‖x - x'‖|) := by
  let d : ℝ := ‖x - x'‖
  let f : Plane → Plane := fun y ↦ ω y • (kernel (x - y) - kernel (x' - y))
  let A : ℝ := (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal
  let D : ℝ := d * (1 + |Real.log d|)
  have hidentity := canonicalVelocity_sub_eq_integral_kernel_difference hω₁ hωTop x x'
  have hnear := near_kernel_difference_integral_bound hωTop hd (rfl : ‖x - x'‖ = d)
  have hmiddle := middle_kernel_difference_integral_bound hωTop hd hdhalf (rfl : ‖x - x'‖ = d)
  have hfar := far_kernel_difference_integral_bound hω₁ hd hdhalf (rfl : ‖x - x'‖ = d)
  have hsubset : Metric.ball x (2 * d) ⊆ Metric.ball x 1 :=
    Metric.ball_subset_ball (by dsimp [d]; linarith)
  have hsplit : (∫ y : Plane, f y) =
      (∫ y in Metric.ball x (2 * d), f y) +
        (∫ y in Metric.ball x 1 \ Metric.ball x (2 * d), f y) +
          ∫ y in (Metric.ball x 1)ᶜ, f y := by
    change (∫ y : Plane, ω y • (kernel (x - y) - kernel (x' - y))) = _
    rw [setIntegral_sdiff Metric.isOpen_ball.measurableSet hidentity.1.integrableOn hsubset]
    have hglobal := (integral_add_compl (s := Metric.ball x 1)
      Metric.isOpen_ball.measurableSet hidentity.1).symm
    dsimp only [f]
    rw [hglobal]
    abel
  have hsplitbound : ‖canonicalVelocity ω x - canonicalVelocity ω x'‖ ≤
      10 * Real.pi * (eLpNorm ω ⊤ volume).toReal * d +
        4 * Real.pi * (eLpNorm ω ⊤ volume).toReal * d * |Real.log d| +
          2 * d * (eLpNorm ω 1 volume).toReal := by
    rw [hidentity.2, hsplit]
    calc
      _ ≤ ‖(∫ y in Metric.ball x (2 * d), f y) +
          ∫ y in Metric.ball x 1 \ Metric.ball x (2 * d), f y‖ +
            ‖∫ y in (Metric.ball x 1)ᶜ, f y‖ := norm_add_le _ _
      _ ≤ (‖∫ y in Metric.ball x (2 * d), f y‖ +
          ‖∫ y in Metric.ball x 1 \ Metric.ball x (2 * d), f y‖) +
            ‖∫ y in (Metric.ball x 1)ᶜ, f y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hnear.2 hmiddle.2) hfar.2
  have hA : 0 ≤ A := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hD : 0 ≤ D := mul_nonneg hd.le (by positivity)
  have htop : (eLpNorm ω ⊤ volume).toReal ≤ A := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hone : (eLpNorm ω 1 volume).toReal ≤ A := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hdD : d ≤ D := by dsimp [D]; nlinarith [abs_nonneg (Real.log d)]
  have hdlogD : d * |Real.log d| ≤ D := by dsimp [D]; nlinarith
  have hfirst : 10 * Real.pi * (eLpNorm ω ⊤ volume).toReal * d ≤ 10 * Real.pi * A * D := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left htop (by positivity)) hdD hd.le (by positivity)
  have hsecond : 4 * Real.pi * (eLpNorm ω ⊤ volume).toReal * d * |Real.log d| ≤
      4 * Real.pi * A * D := by
    rw [mul_assoc (4 * Real.pi * (eLpNorm ω ⊤ volume).toReal)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left htop (by positivity)) hdlogD
      (mul_nonneg hd.le (abs_nonneg _)) (by positivity)
  have hthird : 2 * d * (eLpNorm ω 1 volume).toReal ≤ 2 * A * D := by
    calc
      _ = 2 * (eLpNorm ω 1 volume).toReal * d := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hone (by norm_num)) hdD hd.le (by positivity)
  calc
    _ ≤ _ := hsplitbound
    _ ≤ 10 * Real.pi * A * D + 4 * Real.pi * A * D + 2 * A * D :=
      add_le_add (add_le_add hfirst hsecond) hthird
    _ = (14 * Real.pi + 2) * A * D := by ring
    _ ≤ (20 * Real.pi + 4) * A * D := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos] : 14 * Real.pi + 2 ≤ 20 * Real.pi + 4) hA) hD
    _ = _ := by dsimp [A, D, d]; ring

/-- The actual canonical representative belongs to `L∞`; no finite `q > 2`
interpolation hypothesis is used here. -/
theorem memLp_top_canonicalVelocity_of_memLp_one_top
    {ω : Plane → ℝ} (hω₁ : MemLp ω 1 volume) (hωTop : MemLp ω ⊤ volume) :
    MemLp (canonicalVelocity ω) ⊤ volume := by
  apply memLp_top_of_bound (aestronglyMeasurable_canonicalVelocity hω₁.aestronglyMeasurable)
    (2 * Real.pi * (eLpNorm ω ⊤ volume).toReal + (eLpNorm ω 1 volume).toReal)
  exact Filter.Eventually.of_forall (norm_canonicalVelocity_le_one_top hω₁ hωTop)

/-- Every-time `L¹ ∩ L∞` data satisfy the actual canonical-integral interface.
Absolute convergence is pointwise, while the interface retains its source a.e. semantics. -/
theorem isCanonicalVelocity_of_memLp_one_top
    {ω : ℝ → Plane → ℝ} (hω₁ : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (hωTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) :
    IsCanonicalVelocity ω (fun t ↦ canonicalVelocity (ω t)) := by
  intro t ht
  exact Filter.Eventually.of_forall fun x ↦
    ⟨integrable_vorticity_smul_kernel_of_memLp_one_top (hω₁ t ht) (hωTop t ht) x, rfl⟩

/-- Bounded speed transfers to any a.e. canonical representative at each time.
It does not assert a pointwise bound for arbitrary changes on null sets. -/
theorem IsCanonicalVelocity.norm_ae_le_one_top
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} (hcanonical : IsCanonicalVelocity ω u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hω₁ : MemLp (ω t) 1 volume)
    (hωTop : MemLp (ω t) ⊤ volume) :
    ∀ᵐ x ∂(volume : Measure Plane), ‖u t x‖ ≤
      2 * Real.pi * (eLpNorm (ω t) ⊤ volume).toReal + (eLpNorm (ω t) 1 volume).toReal := by
  filter_upwards [hcanonical t ht] with x hx
  rw [hx.2]
  exact norm_canonicalVelocity_le_one_top hω₁ hωTop x

end EulerLean.Euler
