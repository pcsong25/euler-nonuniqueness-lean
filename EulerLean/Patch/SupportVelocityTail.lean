import EulerLean.Patch.SupportKernelTail
import EulerLean.Patch.RadialSelfMomentKernel

/-!
# Actual inner/tail kernel splitting for support estimates

Source: PDF pp.79--80, the velocity estimate underlying (7.9).
The tail is the literal indicator restriction of the original density.
Its height and mass bounds follow from the actual density and moment24.
All singular rows and point subtractions are integrable before splitting.
No support maximum, characteristic equation or concentration law is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SupportVelocityTail

open Set Filter MeasureTheory Euler SupportKernelTail RadialSelfMomentKernel
open scoped ENNReal Topology

def tailSet (a : ℝ) : Set Plane := {z | a < ‖z‖}

theorem measurableSet_tailSet (a : ℝ) : MeasurableSet (tailSet a) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

def tailDensity (μ : Plane → ℝ) (a : ℝ) : Plane → ℝ := (tailSet a).indicator μ

theorem memLp_tailDensity {μ : Plane → ℝ} {p : ℝ≥0∞} (hμ : MemLp μ p volume) (a : ℝ) :
    MemLp (tailDensity μ a) p volume := MemLp.indicator (measurableSet_tailSet a) hμ

theorem tail_properties {μ : Plane → ℝ} {M : ℝ}
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z) (hM : 0 ≤ M)
    (hheight : ∀ᵐ z ∂(volume : Measure Plane), μ z ≤ M) (a : ℝ) :
    (∀ᵐ z ∂(volume : Measure Plane), 0 ≤ tailDensity μ a z) ∧
      (∀ᵐ z ∂(volume : Measure Plane), tailDensity μ a z ≤ M) ∧
      (∀ᵐ z ∂(volume : Measure Plane), tailDensity μ a z ≤ μ z) := by
  have hall : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ tailDensity μ a z ∧
      tailDensity μ a z ≤ M ∧ tailDensity μ a z ≤ μ z := by
    filter_upwards [hpos, hheight] with z hz hzh
    by_cases hin : z ∈ tailSet a
    · simpa only [tailDensity, indicator_of_mem hin] using And.intro hz (And.intro hzh le_rfl)
    · simpa only [tailDensity, indicator_of_notMem hin] using And.intro le_rfl (And.intro hM hz)
  exact ⟨hall.mono fun _ h => h.1, hall.mono fun _ h => h.2.1, hall.mono fun _ h => h.2.2⟩

/-- The actual original moment24 bounds the true tail mass. Both
the tail density and the weighted original moment are genuinely L1. -/
theorem tail_mass_bound {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z) {R : ℝ}
    (hs : ∀ᵐ z ∂(volume : Measure Plane), z ∉ Metric.closedBall (0 : Plane) R → μ z = 0)
    {a : ℝ} (ha : 0 < a) :
    Integrable (tailDensity μ a) volume ∧ 0 ≤ (∫ z : Plane, tailDensity μ a z) ∧
      (∫ z : Plane, tailDensity μ a z) ≤ radialMoment μ 24 / a ^ 24 := by
  have hi := memLp_one_iff_integrable.mp (memLp_tailDensity h1 a)
  have htpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ tailDensity μ a z := by
    filter_upwards [hpos] with z hz
    exact indicator_nonneg (fun _ _ => hz) z
  have hle : a ^ 24 * (∫ z : Plane, tailDensity μ a z) ≤ radialMoment μ 24 := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hi.const_mul _) (integrable_radial_moment hTop hs 24)
    filter_upwards [hpos] with z hz
    by_cases hin : z ∈ tailSet a
    · have han : a ≤ ‖z‖ := (show a < ‖z‖ from hin).le
      rw [tailDensity, indicator_of_mem hin]
      calc
        _ = μ z * a ^ 24 := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le han 24) hz
    · simp only [tailDensity, indicator_of_notMem hin, mul_zero]
      positivity
  refine ⟨hi, integral_nonneg_of_ae htpos, (le_div_iff₀ (pow_pos ha 24)).mpr ?_⟩
  simpa only [mul_comm] using hle

theorem sqrt_tail_mass_bound {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z) {R : ℝ}
    (hs : ∀ᵐ z ∂(volume : Measure Plane), z ∉ Metric.closedBall (0 : Plane) R → μ z = 0)
    {a : ℝ} (ha : 0 < a) :
    Real.sqrt (∫ z : Plane, tailDensity μ a z) ≤ Real.sqrt (radialMoment μ 24) / a ^ 12 := by
  have hM : 0 ≤ radialMoment μ 24 := integral_nonneg_of_ae (hpos.mono fun z hz => mul_nonneg hz (by positivity))
  have hb := Real.sqrt_le_sqrt (tail_mass_bound h1 hTop hpos hs ha).2.2
  have hp : a ^ 24 = (a ^ 12) ^ 2 := by ring
  simpa only [Real.sqrt_div hM, hp, Real.sqrt_sq (pow_nonneg ha.le 12)] using hb

/-- The actual source disk-height bound controls the singular tail and
the SUBTRACTED point-velocity mass on the same eta^{-1} sqrt(tailmass)
scale. Unit mass is used only after the tail mass inequality is proved. -/
theorem tail_correction_bound_eta {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z) (hmass : (∫ z : Plane, μ z) = 1)
    {η : ℝ} (hη : 0 < η)
    (hheight : ∀ᵐ z ∂(volume : Measure Plane), μ z ≤ (Real.pi * η ^ 2)⁻¹)
    {y : Plane} (hy : η ≤ ‖y‖) (a : ℝ) :
    Integrable (fun z : Plane => tailDensity μ a z • (kernel (y - z) - kernel y)) volume ∧
      ‖∫ z : Plane, tailDensity μ a z • (kernel (y - z) - kernel y)‖ ≤
        (2 * Real.pi + 2) / η * Real.sqrt (∫ z : Plane, tailDensity μ a z) := by
  have hpi : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hden : η ^ 2 ≤ Real.pi * η ^ 2 :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (sq_nonneg η)]
  have hheight' : ∀ᵐ z ∂(volume : Measure Plane), μ z ≤ (η⁻¹) ^ 2 := by
    filter_upwards [hheight] with z hz
    have hh := one_div_le_one_div_of_le (sq_pos_of_pos hη) hden
    apply hz.trans
    convert! hh using 1 <;> field_simp
  let f := tailDensity μ a
  let m := ∫ z : Plane, f z
  have hf1 := memLp_tailDensity h1 a
  have hfTop := memLp_tailDensity hTop a
  have hfp := tail_properties hpos (sq_nonneg (η⁻¹)) hheight' a
  have hfi := memLp_one_iff_integrable.mp hf1
  have hm : 0 ≤ m := integral_nonneg_of_ae hfp.1
  have hm1 : m ≤ 1 := by
    rw [← hmass]
    exact integral_mono_ae hfi (memLp_one_iff_integrable.mp h1) hfp.2.2
  have hkernel := kernelIntegral_le_sqrt_mass_height hf1 hfTop hfp.1 (sq_nonneg (η⁻¹)) hfp.2.1 y
  rw [Real.sqrt_mul (sq_nonneg (η⁻¹)), Real.sqrt_sq (inv_nonneg.mpr hη.le)] at hkernel
  have hrow := integrable_vorticity_smul_kernel_of_memLp_one_top hf1 hfTop y
  have hpoint := hfi.smul_const (kernel y)
  have hscalar := integrable_kernelDensity hf1 hfTop hfp.1 y
  have hvel : ‖canonicalVelocity f y‖ ≤ kernelIntegral f y := by
    apply norm_integral_le_of_norm_le hscalar
    filter_upwards [hfp.1] with z hz
    change 0 ≤ f z at hz
    change ‖f z • kernel (y - z)‖ ≤ ‖kernel (y - z)‖ * f z
    rw [norm_smul, Real.norm_of_nonneg hz, mul_comm]
  have hpointBound : ‖m • kernel y‖ ≤ Real.sqrt m / η := by
    rw [norm_smul, Real.norm_of_nonneg hm, norm_kernel, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left hm hη hy).trans
      (div_le_div_of_nonneg_right (Real.le_sqrt_self_iff.mpr hm1) hη.le)
  have heq : (fun z : Plane => f z • (kernel (y - z) - kernel y)) =
      fun z => f z • kernel (y - z) - f z • kernel y := by
    funext z
    exact smul_sub _ _ _
  refine ⟨by rw [heq]; exact hrow.sub hpoint, ?_⟩
  change ‖∫ z : Plane, f z • (kernel (y - z) - kernel y)‖ ≤ _
  rw [heq, integral_sub hrow hpoint, integral_smul_const]
  calc
    _ ≤ ‖canonicalVelocity f y‖ + ‖m • kernel y‖ := norm_sub_le _ _
    _ ≤ (2 * Real.pi + 1) * (η⁻¹ * Real.sqrt m) + Real.sqrt m / η :=
      add_le_add (hvel.trans hkernel) hpointBound
    _ = _ := by dsimp only [m, f]; ring

/-- The exact kernel difference gives the smaller-radius gain on the
inner half ball. The zero cases use the actual totalized kernel. -/
theorem norm_kernel_difference_inner {y z : Plane} (hz : ‖z‖ ≤ ‖y‖ / 2) :
    ‖kernel (y - z) - kernel y‖ ≤ 2 * ‖z‖ / ‖y‖ ^ 2 := by
  by_cases hz0 : z = 0
  · simp only [hz0, sub_zero, sub_self, norm_zero, mul_zero, zero_div, le_refl]
  rw [norm_sub_rev]
  apply norm_kernel_sub_le_two_dist_div_norm_sq (norm_pos_iff.mpr hz0)
    (show ‖y - (y - z)‖ = ‖z‖ by congr 1; abel)
  linarith

/-- The inner corrected velocity is genuinely integrable and gains
the ACTUAL first moment. No presumed variance or support-growth bound
is substituted for this original weighted integral. -/
theorem inner_correction_bound {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z) {R : ℝ}
    (hs : ∀ᵐ z ∂(volume : Measure Plane), z ∉ Metric.closedBall (0 : Plane) R → μ z = 0) (y : Plane) :
    Integrable (fun z : Plane => μ z • (kernel (y - z) - kernel y)) volume ∧
      ‖∫ z in Metric.closedBall (0 : Plane) (‖y‖ / 2), μ z • (kernel (y - z) - kernel y)‖ ≤
        2 * radialMoment μ 1 / ‖y‖ ^ 2 := by
  have hrow := integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop y
  have hpoint := (memLp_one_iff_integrable.mp h1).smul_const (kernel y)
  have heq : (fun z : Plane => μ z • (kernel (y - z) - kernel y)) =
      fun z => μ z • kernel (y - z) - μ z • kernel y := by funext z; exact smul_sub _ _ _
  have hi : Integrable (fun z : Plane => μ z • (kernel (y - z) - kernel y)) volume := by
    rw [heq]
    exact hrow.sub hpoint
  have hM1 : Integrable (fun z : Plane => μ z * ‖z‖) volume := by
    simpa only [pow_one] using integrable_radial_moment hTop hs 1
  have hM1pos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z * ‖z‖ :=
    hpos.mono fun z hz => mul_nonneg hz (norm_nonneg _)
  have hcoeff : 0 ≤ 2 / ‖y‖ ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z in Metric.closedBall (0 : Plane) (‖y‖ / 2), (2 / ‖y‖ ^ 2) * (μ z * ‖z‖) := by
      apply norm_integral_le_of_norm_le (hM1.integrableOn.const_mul _)
      filter_upwards [hpos.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz hzin
      have hzn : ‖z‖ ≤ ‖y‖ / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hzin
      rw [norm_smul, Real.norm_of_nonneg hz]
      exact (mul_le_mul_of_nonneg_left (norm_kernel_difference_inner hzn) hz).trans_eq (by ring)
    _ = (2 / ‖y‖ ^ 2) * ∫ z in Metric.closedBall (0 : Plane) (‖y‖ / 2), μ z * ‖z‖ := integral_const_mul _ _
    _ ≤ (2 / ‖y‖ ^ 2) * ∫ z : Plane, μ z * ‖z‖ :=
      mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self hM1pos hM1) hcoeff
    _ = _ := by simp only [radialMoment, pow_one]; ring

/-- The explicit source half-radius tail mass bound. -/
theorem tail_mass_bound_half {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z) {R : ℝ}
    (hs : ∀ᵐ z ∂(volume : Measure Plane), z ∉ Metric.closedBall (0 : Plane) R → μ z = 0)
    {y : Plane} (hy : 0 < ‖y‖) :
    (∫ z : Plane, tailDensity μ (‖y‖ / 2) z) ≤ (2 : ℝ) ^ 24 * radialMoment μ 24 / ‖y‖ ^ 24 := by
  apply (tail_mass_bound h1 hTop hpos hs (half_pos hy)).2.2.trans_eq
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- Actual pointwise self-velocity estimate underlying (7.9). The inner
part is bounded by M1/|y|^2; the genuine moment24 tail contributes
eta^{-1} sqrt(M24)/|y|^12. No radius maximum or characteristic inequality
is an input, and both singular parts are integrated before subtraction. -/
theorem canonical_sub_point_bound {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ z ∂(volume : Measure Plane), 0 ≤ μ z) (hmass : (∫ z : Plane, μ z) = 1) {R : ℝ}
    (hs : ∀ᵐ z ∂(volume : Measure Plane), z ∉ Metric.closedBall (0 : Plane) R → μ z = 0)
    {η : ℝ} (hη : 0 < η)
    (hheight : ∀ᵐ z ∂(volume : Measure Plane), μ z ≤ (Real.pi * η ^ 2)⁻¹)
    {y : Plane} (hy : η ≤ ‖y‖) :
    Integrable (fun z : Plane => μ z • (kernel (y - z) - kernel y)) volume ∧
      ‖canonicalVelocity μ y - kernel y‖ ≤ 2 * radialMoment μ 1 / ‖y‖ ^ 2 +
        ((2 : ℝ) ^ 12 * (2 * Real.pi + 2) / η) * Real.sqrt (radialMoment μ 24) / ‖y‖ ^ 12 := by
  let a := ‖y‖ / 2
  let A := Metric.closedBall (0 : Plane) a
  have ha : 0 < a := half_pos (hη.trans_le hy)
  have hinner := inner_correction_bound h1 hTop hpos hs y
  have htail := tail_correction_bound_eta h1 hTop hpos hmass hη hheight hy a
  have hrow := integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop y
  have hpoint := (memLp_one_iff_integrable.mp h1).smul_const (kernel y)
  have hfield : canonicalVelocity μ y - kernel y = ∫ z : Plane, μ z • (kernel (y - z) - kernel y) := by
    simp_rw [smul_sub]
    rw [integral_sub hrow hpoint, integral_smul_const, hmass, one_smul]
    rfl
  have hAc : Aᶜ = tailSet a := by
    ext z
    simp only [A, tailSet, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq, not_le]
  have htailEq : (∫ z in Aᶜ, μ z • (kernel (y - z) - kernel y)) =
      ∫ z : Plane, tailDensity μ a z • (kernel (y - z) - kernel y) := by
    rw [hAc, ← integral_indicator (measurableSet_tailSet a)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      by_cases hin : z ∈ tailSet a
      · simp only [tailDensity, indicator_of_mem hin]
      · simp only [tailDensity, indicator_of_notMem hin, zero_smul]
  have hsqrt := sqrt_tail_mass_bound h1 hTop hpos hs ha
  have htailMoment : (2 * Real.pi + 2) / η * Real.sqrt (∫ z : Plane, tailDensity μ a z) ≤
      ((2 : ℝ) ^ 12 * (2 * Real.pi + 2) / η) * Real.sqrt (radialMoment μ 24) / ‖y‖ ^ 12 := by
    calc
      _ ≤ (2 * Real.pi + 2) / η * (Real.sqrt (radialMoment μ 24) / a ^ 12) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = _ := by dsimp only [a]; rw [div_pow, div_div_eq_mul_div]; ring
  refine ⟨hinner.1, ?_⟩
  rw [hfield, ← integral_add_compl Metric.isClosed_closedBall.measurableSet hinner.1]
  exact (norm_add_le _ _).trans (add_le_add hinner.2 (by rw [htailEq]; exact htail.2.trans htailMoment))

end EulerLean.Patch.SupportVelocityTail
