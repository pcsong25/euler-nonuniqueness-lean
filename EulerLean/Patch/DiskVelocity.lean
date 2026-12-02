import EulerLean.Patch.AngularKernelAverage
import EulerLean.Patch.DiskDensity
import EulerLean.Euler.CanonicalVelocity

/-!
# The genuine canonical velocity of a normalized disk

Source: the disk self velocity in the proof of Lemma3.4, original PDF p.82.
The literal density is (pi*eta^2)^(-1) times the open-disk indicator.
Its true L1/L3 membership supplies absolute convolution integrability at
EVERY observation point. Polar absolute integrability is transferred
through the nonnegative norm formula BEFORE Bochner Fubini.

The proved angular average is used for almost every radial variable;
the only excluded pole radius is a genuine Lebesgue-null singleton.
The finite radial integral therefore gives the exact formula at the
origin AND the disk boundary, without a presumed circulation, weak curl
or continuity principle. The signed unit disk has velocity epsilon*y^perp
inside and epsilon*K(y) outside, agreeing on its unit boundary. The kernel
has NO 1/(2*pi) factor. No boundary-contour equation or full Lemma3.4 is
claimed by this component.
-/

noncomputable section
namespace EulerLean.Patch.DiskVelocity
open Set MeasureTheory Metric EulerLean.Euler
open scoped Interval ENNReal

theorem circleMap_eq_kernelCircle (r θ : ℝ) :
    circleMap 0 r θ = kernelCircle r θ := by
  simp [circleMap_zero, Complex.exp_mul_I, kernelCircle]

theorem integrable_disk_kernel (η : ℝ) (x : Plane) :
    Integrable (fun y : Plane => DiskDensity.density η y • kernel (x - y)) volume :=
  integrable_vorticity_smul_kernel (DiskDensity.memLp_density η 1) (DiskDensity.memLp_density η 3) x

/-- True norm integrability precedes the vector polar/Fubini calculation. -/
theorem polar_integrable_disk_kernel (η : ℝ) (x : Plane) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 •
      (DiskDensity.density η (kernelCircle p.1 p.2) • kernel (x - kernelCircle p.1 p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  let F : Plane → Plane := fun y => DiskDensity.density η y • kernel (x - y)
  have hF : Measurable F := (DiskDensity.measurable_density η).smul
    (measurable_kernel.comp (measurable_const.sub measurable_id))
  have hn := polar_integrable_of_measurable_integrable hF.norm (integrable_disk_kernel η x).norm
  apply hn.mono' ((measurable_fst.smul
    (hF.comp continuous_uncurry_kernelCircle.measurable)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  change ‖p.1 • F (kernelCircle p.1 p.2)‖ ≤ p.1 * ‖F (kernelCircle p.1 p.2)‖
  rw [norm_smul, Real.norm_of_nonneg hp.1.le]

theorem angular_density_integral {η r : ℝ} {x : Plane} (hr : 0 < r) (hx : ‖x‖ ≠ r) :
    (∫ θ in Ioo (-Real.pi) Real.pi, r •
      (DiskDensity.density η (kernelCircle r θ) • kernel (x - kernelCircle r θ))) =
      if r < min η ‖x‖ then
        (r * (Real.pi * η ^ 2)⁻¹ * (2 * Real.pi)) • kernel x else 0 := by
  have hdc : ∀ θ, DiskDensity.density η (kernelCircle r θ) =
      if r < η then (Real.pi * η ^ 2)⁻¹ else 0 := by
    intro θ
    by_cases h : r < η
    · rw [if_pos h, DiskDensity.density_of_mem]
      simpa only [mem_ball, dist_zero_right, norm_kernelCircle_eq_abs, abs_of_pos hr] using h
    · rw [if_neg h, DiskDensity.density_of_notMem]
      simpa only [mem_ball, dist_zero_right, norm_kernelCircle_eq_abs, abs_of_pos hr] using h
  simp_rw [hdc]
  by_cases hη : r < η
  · simp only [if_pos hη]
    rw [integral_smul, integral_smul]
    have hc := AngularKernelAverage.integral_kernel_circle_symmetric hr hx
    simp_rw [circleMap_eq_kernelCircle] at hc
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hc]
    by_cases hxn : r < ‖x‖
    · rw [if_pos hxn, if_pos (lt_min hη hxn)]
      simp only [smul_smul, mul_assoc]
    · rw [if_neg hxn, if_neg (fun h => hxn (lt_of_lt_of_le h (min_le_right _ _)))]
      simp
  · simp only [if_neg hη, zero_smul, smul_zero, integral_zero]
    rw [if_neg (fun h => hη (lt_of_lt_of_le h (min_le_left _ _)))]

/-- The exact pointwise convolution, including the origin and boundary. -/
theorem canonicalVelocity_eq_min {η : ℝ} (hη : 0 < η) (x : Plane) :
    canonicalVelocity (DiskDensity.density η) x =
      ((min η ‖x‖) ^ 2 / η ^ 2) • kernel x := by
  have hp := polar_integrable_disk_kernel η x
  change (∫ y : Plane, DiskDensity.density η y • kernel (x - y)) = _
  rw [← Complex.integral_comp_polarCoord_symm
    (fun y : Plane => DiskDensity.density η y • kernel (x - y))]
  simp only [polarCoord_target, polarCoord_symm_eq_kernelCircle]
  rw [Measure.volume_eq_prod] at hp ⊢
  rw [setIntegral_prod _ hp]
  have hae : (fun r : ℝ => ∫ θ in Ioo (-Real.pi) Real.pi, r •
      (DiskDensity.density η (kernelCircle r θ) • kernel (x - kernelCircle r θ))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) (min η ‖x‖)).indicator
        (fun r => (r * (Real.pi * η ^ 2)⁻¹ * (2 * Real.pi)) • kernel x) := by
    have hn : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), r ≠ ‖x‖ := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hn] with r hr hneq
    rw [angular_density_integral hr hneq.symm]
    by_cases h : r < min η ‖x‖
    · rw [if_pos h, indicator_of_mem (show r ∈ Ioo (0 : ℝ) (min η ‖x‖) from ⟨hr, h⟩)]
    · rw [if_neg h, indicator_of_notMem (show r ∉ Ioo (0 : ℝ) (min η ‖x‖) from fun hz => h hz.2)]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self,
    integral_smul_const, integral_mul_const, integral_mul_const]
  have hL : 0 ≤ min η ‖x‖ := le_min hη.le (norm_nonneg x)
  have hrad : (∫ r : ℝ in Ioo (0 : ℝ) (min η ‖x‖), r) = (min η ‖x‖) ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL, integral_id]
    ring
  rw [hrad]
  congr 1
  field_simp [hη.ne', Real.pi_ne_zero]

theorem norm_sq_smul_kernel (x : Plane) : ‖x‖ ^ 2 • kernel x = perp x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [kernel, smul_smul, Complex.normSq_eq_norm_sq,
      mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul]

theorem canonicalVelocity_inside {η : ℝ} (hη : 0 < η) {x : Plane} (hx : ‖x‖ ≤ η) :
    canonicalVelocity (DiskDensity.density η) x = (η ^ 2)⁻¹ • perp x := by
  rw [canonicalVelocity_eq_min hη, min_eq_right hx, div_eq_mul_inv,
    mul_comm, mul_smul, norm_sq_smul_kernel]

theorem canonicalVelocity_outside {η : ℝ} (hη : 0 < η) {x : Plane} (hx : η ≤ ‖x‖) :
    canonicalVelocity (DiskDensity.density η) x = kernel x := by
  rw [canonicalVelocity_eq_min hη, min_eq_left hx,
    div_self (pow_ne_zero 2 hη.ne'), one_smul]

theorem integrable_signed_disk_kernel (ε η : ℝ) (x : Plane) :
    Integrable (fun y : Plane => (ε * DiskDensity.density η y) • kernel (x - y)) volume := by
  have hi : Integrable (fun y : Plane => ε •
      (DiskDensity.density η y • kernel (x - y))) volume :=
    (integrable_disk_kernel η x).smul ε
  convert hi using 1
  funext y
  exact mul_smul ε (DiskDensity.density η y) (kernel (x - y))

theorem canonicalVelocity_signed_disk (ε : ℝ) {η : ℝ} (hη : 0 < η) (x : Plane) :
    canonicalVelocity (fun y => ε * DiskDensity.density η y) x =
      if ‖x‖ ≤ η then (ε / η ^ 2) • perp x else ε • kernel x := by
  have hscale : canonicalVelocity (fun y => ε * DiskDensity.density η y) x =
      ε • canonicalVelocity (DiskDensity.density η) x := by
    change (∫ y : Plane, (ε * DiskDensity.density η y) • kernel (x - y)) = _
    simp_rw [mul_smul]
    exact integral_smul ε _
  rw [hscale]
  by_cases hx : ‖x‖ ≤ η
  · rw [if_pos hx, canonicalVelocity_inside hη hx, smul_smul, div_eq_mul_inv]
  · rw [if_neg hx, canonicalVelocity_outside hη (le_of_not_ge hx)]

theorem canonicalVelocity_unit_disk (ε : ℝ) (x : Plane) :
    canonicalVelocity (fun y => ε * DiskDensity.density 1 y) x =
      if ‖x‖ ≤ 1 then ε • perp x else ε • kernel x := by
  simpa only [one_pow, div_one] using canonicalVelocity_signed_disk ε (by norm_num : (0 : ℝ) < 1) x

theorem canonicalVelocity_unit_circle (ε θ : ℝ) :
    canonicalVelocity (fun y => ε * DiskDensity.density 1 y) (circleMap 0 1 θ) =
      ε • perp (circleMap 0 1 θ) := by
  rw [canonicalVelocity_unit_disk, if_pos]
  simp only [norm_circleMap_zero, abs_one, le_refl]

end EulerLean.Patch.DiskVelocity
