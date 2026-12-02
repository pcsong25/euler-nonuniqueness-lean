import EulerLean.Euler.KernelCurl
import EulerLean.Foundation.KernelEstimates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact radial integrals for the normalized singular kernel

Source: the Yudovich kernel estimates used in Lemma 6.2, PDF p. 64,
arXiv:2610.40553v1. These are actual Lebesgue integrals for `K=x^⊥/|x|²`.
Absolute integrability precedes every real-valued integral formula.
-/

namespace EulerLean.Euler

open MeasureTheory Measure Set
open scoped ENNReal Interval

/-- Nonnegative polar change of variables transfers actual absolute finiteness
for any measurable integrable scalar function, before using Bochner Fubini. -/
theorem polar_integrable_of_measurable_integrable {F : Plane → ℝ}
    (hF : Measurable F) (hint : Integrable F volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * F (kernelCircle p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  refine ⟨(measurable_fst.mul
    (hF.comp continuous_uncurry_kernelCircle.measurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * ‖F (kernelCircle p.1 p.2)‖ₑ := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simp only [enorm_mul, Real.enorm_of_nonneg hp.1.le]
    _ = ∫⁻ z : Plane, ‖F z‖ₑ := by
      simpa only [polarCoord_target, polarCoord_symm_eq_kernelCircle, smul_eq_mul] using
        Complex.lintegral_comp_polarCoord_symm (fun z : Plane ↦ ‖F z‖ₑ)
    _ < ⊤ := hasFiniteIntegral_iff_enorm.mp hint.hasFiniteIntegral

/-- Exact real radial integration with the standard planar angular measure
`2π`. The full polar absolute-integrability certificate is proved first. -/
theorem integral_radial_complex {f : ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun z : Plane ↦ f ‖z‖) volume) :
    (∫ z : Plane, f ‖z‖) = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * f r := by
  have hpolar := polar_integrable_of_measurable_integrable (hf.comp measurable_norm) hint
  have heq : (fun p : ℝ × ℝ ↦ p.1 * f ‖kernelCircle p.1 p.2‖) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)]
      (fun p : ℝ × ℝ ↦ p.1 * f p.1) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    rw [norm_kernelCircle_eq_abs, abs_of_pos hp.1]
  have hpolar' : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f p.1)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := hpolar.congr heq
  rw [← Complex.integral_comp_polarCoord_symm (fun z : Plane ↦ f ‖z‖)]
  simp only [polarCoord_target, polarCoord_symm_eq_kernelCircle, smul_eq_mul]
  rw [integral_congr_ae heq]
  rw [Measure.volume_eq_prod] at hpolar' ⊢
  rw [setIntegral_prod _ hpolar']
  have hangular (r : ℝ) : (∫ θ in Ioo (-Real.pi) Real.pi, r * f r) =
      (2 * Real.pi) * (r * f r) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
    ring
  simp only [hangular]
  exact integral_const_mul _ _

/-- The exact local `L¹` norm of the manuscript's kernel. Its actual
integrability follows from the already proved two-dimensional singular bound. -/
theorem integral_norm_kernel_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : Plane ↦ ‖kernel z‖) (Metric.ball 0 R) volume ∧
      (∫ z in Metric.ball (0 : Plane) R, ‖kernel z‖) = 2 * Real.pi * R := by
  have hint : IntegrableOn (fun z : Plane ↦ ‖kernel z‖) (Metric.ball 0 R) volume :=
    (integrableOn_kernel_ball R).norm
  refine ⟨hint, ?_⟩
  let f : ℝ → ℝ := (Iio R).indicator (fun r ↦ r⁻¹)
  have hf : Measurable f := measurable_inv.indicator measurableSet_Iio
  have heq : (fun z : Plane ↦ f ‖z‖) = (Metric.ball (0 : Plane) R).indicator (fun z ↦ ‖kernel z‖) := by
    funext z
    by_cases hz : ‖z‖ < R
    · simp only [f, indicator_of_mem (show ‖z‖ ∈ Iio R from hz), indicator_of_mem (show z ∈ Metric.ball 0 R from by
        simpa only [Metric.mem_ball, dist_zero_right] using hz), norm_kernel]
    · simp only [f, indicator_of_notMem (show ‖z‖ ∉ Iio R from hz), indicator_of_notMem (show z ∉ Metric.ball 0 R from by
        simpa only [Metric.mem_ball, dist_zero_right] using hz)]
  have hfint : Integrable (fun z : Plane ↦ f ‖z‖) volume := by
    rw [heq]
    exact hint.integrable_indicator Metric.isOpen_ball.measurableSet
  have hradial := integral_radial_complex hf hfint
  rw [heq, integral_indicator Metric.isOpen_ball.measurableSet] at hradial
  rw [hradial]
  have hradeq : (fun r : ℝ ↦ r * f r) =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) R).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := hr
    by_cases hrR : r < R
    · simp only [f, indicator_of_mem (show r ∈ Iio R from hrR),
        indicator_of_mem (show r ∈ Ioo (0 : ℝ) R from ⟨hrpos, hrR⟩)]
      exact mul_inv_cancel₀ hrpos.ne'
    · simp only [f, indicator_of_notMem (show r ∉ Iio R from hrR), mul_zero,
        indicator_of_notMem (show r ∉ Ioo (0 : ℝ) R from fun h ↦ hrR h.2)]
  rw [integral_congr_ae hradeq, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self, setIntegral_const,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hR.le, smul_eq_mul, mul_one]

/-- The inverse square is genuinely integrable on every finite annulus bounded
away from the pole; no logarithmic formula is used to infer finiteness. -/
theorem integrableOn_norm_inv_sq_annulus {r R : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : Plane ↦ (‖z‖ ^ 2)⁻¹) {z | r < ‖z‖ ∧ ‖z‖ < R} volume := by
  let A : Set Plane := {z | r < ‖z‖ ∧ ‖z‖ < R}
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
  have hAsub : A ⊆ Metric.ball 0 R := fun z hz ↦ by
    simpa only [Metric.mem_ball, dist_zero_right] using hz.2
  have hconst : IntegrableOn (fun _ : Plane ↦ (r ^ 2)⁻¹) A volume :=
    (integrableOn_const measure_ball_ne_top :
      IntegrableOn (fun _ : Plane ↦ (r ^ 2)⁻¹) (Metric.ball 0 R) volume).mono_set hAsub
  apply hconst.mono' (measurable_norm.pow_const (2 : ℕ)).inv.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem hA] with z hz
  change ‖(‖z‖ ^ 2)⁻¹‖ ≤ (r ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖))]
  simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hr)
    (pow_le_pow_left₀ hr.le hz.1.le 2)

/-- The exact critical annulus integral, with actual absolute integrability
proved before polar change of variables and the real logarithmic FTC formula. -/
theorem integral_norm_inv_sq_annulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IntegrableOn (fun z : Plane ↦ (‖z‖ ^ 2)⁻¹) {z | r < ‖z‖ ∧ ‖z‖ < R} volume ∧
      (∫ z : Plane in {z | r < ‖z‖ ∧ ‖z‖ < R}, (‖z‖ ^ 2)⁻¹) =
        2 * Real.pi * Real.log (R / r) := by
  have hint := integrableOn_norm_inv_sq_annulus (R := R) hr
  refine ⟨hint, ?_⟩
  let A : Set Plane := {z | r < ‖z‖ ∧ ‖z‖ < R}
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
  let f : ℝ → ℝ := (Ioo r R).indicator (fun ρ ↦ (ρ ^ 2)⁻¹)
  have hf : Measurable f := (measurable_id.pow_const (2 : ℕ)).inv.indicator measurableSet_Ioo
  have heq : (fun z : Plane ↦ f ‖z‖) = A.indicator (fun z ↦ (‖z‖ ^ 2)⁻¹) := by
    funext z
    by_cases hz : ‖z‖ ∈ Ioo r R
    · simp only [f, indicator_of_mem hz, indicator_of_mem (show z ∈ A from hz)]
    · simp only [f, indicator_of_notMem hz, indicator_of_notMem (show z ∉ A from hz)]
  have hfint : Integrable (fun z : Plane ↦ f ‖z‖) volume := by
    rw [heq]
    exact hint.integrable_indicator hA
  have hradial := integral_radial_complex hf hfint
  rw [heq, integral_indicator hA] at hradial
  rw [hradial]
  have hradeq : (fun ρ : ℝ ↦ ρ * f ρ) =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
      (Ioo r R).indicator (fun ρ ↦ ρ⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρpos : 0 < ρ := hρ
    by_cases hρA : ρ ∈ Ioo r R
    · simp only [f, indicator_of_mem hρA]
      field_simp
    · simp only [f, indicator_of_notMem hρA, mul_zero]
  have hsubset : Ioo r R ⊆ Ioi (0 : ℝ) := fun ρ hρ ↦ hr.trans hρ.1
  rw [integral_congr_ae hradeq, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsubset, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hrR.le, integral_inv_of_pos hr (hr.trans hrR)]

/-- The real-power notation for the same actual inverse-square radial kernel. -/
theorem norm_rpow_neg_two (z : Plane) : ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ := by
  rw [Real.rpow_neg (norm_nonneg z), Real.rpow_two]

/-- The exact annulus formula in the source's `|z|⁻²` real-power notation. -/
theorem integral_norm_rpow_neg_two_annulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IntegrableOn (fun z : Plane ↦ ‖z‖ ^ (-2 : ℝ)) {z | r < ‖z‖ ∧ ‖z‖ < R} volume ∧
      (∫ z : Plane in {z | r < ‖z‖ ∧ ‖z‖ < R}, ‖z‖ ^ (-2 : ℝ)) =
        2 * Real.pi * Real.log (R / r) := by
  simpa only [norm_rpow_neg_two] using integral_norm_inv_sq_annulus hr hrR

end EulerLean.Euler
