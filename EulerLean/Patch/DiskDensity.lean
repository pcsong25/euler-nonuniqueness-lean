import EulerLean.Euler.KernelRadialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The literal normalized initial disk density

Source: Lemma 3.2 and Section 7.1, PDF pp.24–25,75–80. The actual real
density is (pi*eta^2)^(-1) times the indicator of the open Euclidean disk.
Measurability, every Lp membership, compact topological support and genuine
weighted integrability precede the mass, centroid and radial moment
formulas. The angular normalization is the actual complex Lebesgue volume,
pi*eta^2, and the proved polar factor 2*pi. No rearrangement or energy
comparison is assumed or asserted.
-/

noncomputable section

namespace EulerLean.Patch.DiskDensity

open Set Filter MeasureTheory EulerLean.Euler
open scoped ENNReal Topology Interval

def density (η : ℝ) : Plane → ℝ :=
  (Metric.ball (0 : Plane) η).indicator (fun _ => (Real.pi * η ^ 2)⁻¹)

theorem density_of_mem {η : ℝ} {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) η) :
    density η x = (Real.pi * η ^ 2)⁻¹ := indicator_of_mem hx _

theorem density_of_notMem {η : ℝ} {x : Plane} (hx : x ∉ Metric.ball (0 : Plane) η) :
    density η x = 0 := indicator_of_notMem hx _

theorem measurable_density (η : ℝ) : Measurable (density η) :=
  measurable_const.indicator measurableSet_ball

theorem density_nonneg (η : ℝ) (x : Plane) : 0 ≤ density η x := by
  by_cases hx : x ∈ Metric.ball (0 : Plane) η
  · rw [density_of_mem hx]
    positivity
  · rw [density_of_notMem hx]

theorem density_le (η : ℝ) (x : Plane) : density η x ≤ (Real.pi * η ^ 2)⁻¹ := by
  by_cases hx : x ∈ Metric.ball (0 : Plane) η
  · rw [density_of_mem hx]
  · rw [density_of_notMem hx]
    positivity

theorem density_neg (η : ℝ) (x : Plane) : density η (-x) = density η x := by
  by_cases hx : x ∈ Metric.ball (0 : Plane) η
  · have hneg : -x ∈ Metric.ball (0 : Plane) η := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx
    rw [density_of_mem hx, density_of_mem hneg]
  · have hneg : -x ∉ Metric.ball (0 : Plane) η := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx
    rw [density_of_notMem hx, density_of_notMem hneg]

theorem support_density {η : ℝ} (hη : 0 < η) : Function.support (density η) = Metric.ball (0 : Plane) η := by
  ext x
  by_cases hx : x ∈ Metric.ball (0 : Plane) η
  · simp only [Function.mem_support, density_of_mem hx, hx, iff_true]
    exact inv_ne_zero (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hη.ne'))
  · simp only [Function.mem_support, density_of_notMem hx, ne_eq, not_true_eq_false, hx]

theorem tsupport_density {η : ℝ} (hη : 0 < η) : tsupport (density η) = Metric.closedBall (0 : Plane) η := by
  rw [tsupport, support_density hη, closure_ball (0 : Plane) hη.ne']

theorem hasCompactSupport_density {η : ℝ} (hη : 0 < η) : HasCompactSupport (density η) := by
  rw [HasCompactSupport, tsupport_density hη]
  exact isCompact_closedBall _ _

theorem memLp_density (η : ℝ) (r : ℝ≥0∞) : MemLp (density η) r volume :=
  memLp_indicator_const r measurableSet_ball _ (Or.inr measure_ball_ne_top)

theorem integrable_density (η : ℝ) : Integrable (density η) volume :=
  memLp_one_iff_integrable.mp (memLp_density η 1)

/-- The actual planar volume normalization is established before the
unit-mass identity, including its finite real conversion. -/
theorem volume_ball_toReal {η : ℝ} (hη : 0 < η) :
    (volume (Metric.ball (0 : Plane) η)).toReal = Real.pi * η ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hη.le]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

theorem integral_density {η : ℝ} (hη : 0 < η) : (∫ x : Plane, density η x) = 1 := by
  change (∫ x : Plane, (Metric.ball (0 : Plane) η).indicator (fun _ => (Real.pi * η ^ 2)⁻¹) x) = _
  rw [integral_indicator measurableSet_ball, setIntegral_const, Measure.real, volume_ball_toReal hη,
    smul_eq_mul, mul_inv_cancel₀ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hη.ne'))]

/-- Continuous weights are genuinely integrable against the actual disk
density; no bounded-support integral is interpreted by totalization. -/
theorem integrable_density_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (η : ℝ) {F : Plane → E} (hF : Continuous F) :
    Integrable (fun x => density η x • F x) volume := by
  have hi : IntegrableOn F (Metric.ball (0 : Plane) η) volume :=
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) η)).mono_set Metric.ball_subset_closedBall
  have heq : (fun x => density η x • F x) =
      (Metric.ball (0 : Plane) η).indicator (fun x => (Real.pi * η ^ 2)⁻¹ • F x) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Plane) η <;> simp only [density, indicator, hx, ↓reduceIte, zero_smul]
  rw [heq]
  have hci : IntegrableOn (fun x => (Real.pi * η ^ 2)⁻¹ • F x) (Metric.ball (0 : Plane) η) volume :=
    hi.smul _
  exact hci.integrable_indicator measurableSet_ball

theorem integrable_radial_moment (η : ℝ) (n : ℕ) :
    Integrable (fun x : Plane => density η x * ‖x‖ ^ n) volume := by
  simpa only [smul_eq_mul, Pi.pow_apply] using integrable_density_smul η (continuous_norm.pow n)

/-- Genuine absolute integrability on the finite disk precedes polar
integration. This auxiliary formula holds for every natural power. -/
theorem integral_norm_pow_ball {η : ℝ} (hη : 0 < η) (n : ℕ) :
    IntegrableOn (fun x : Plane => ‖x‖ ^ n) (Metric.ball (0 : Plane) η) volume ∧
      (∫ x : Plane in Metric.ball (0 : Plane) η, ‖x‖ ^ n) =
        2 * Real.pi * η ^ (n + 2) / ((n : ℝ) + 2) := by
  have hi : IntegrableOn (fun x : Plane => ‖x‖ ^ n) (Metric.ball (0 : Plane) η) volume :=
    ((continuous_norm.pow n).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) η)).mono_set
      Metric.ball_subset_closedBall
  refine ⟨hi, ?_⟩
  let f : ℝ → ℝ := (Iio η).indicator (fun r => r ^ n)
  have hf : Measurable f := (measurable_id.pow_const n).indicator measurableSet_Iio
  have heq : (fun x : Plane => f ‖x‖) =
      (Metric.ball (0 : Plane) η).indicator (fun x => ‖x‖ ^ n) := by
    funext x
    by_cases hx : ‖x‖ < η <;> simp only [f, indicator, mem_Iio, Metric.mem_ball, dist_zero_right, hx, ↓reduceIte]
  have hfi : Integrable (fun x : Plane => f ‖x‖) volume := by
    rw [heq]
    exact hi.integrable_indicator measurableSet_ball
  have hp := integral_radial_complex hf hfi
  rw [heq, integral_indicator measurableSet_ball] at hp
  rw [hp]
  have hradeq : (fun r : ℝ => r * f r) =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) η).indicator (fun r => r ^ (n + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases hri : r < η
    · simp only [f, indicator_of_mem (show r ∈ Iio η from hri),
        indicator_of_mem (show r ∈ Ioo (0 : ℝ) η from ⟨hr, hri⟩)]
      rw [pow_succ, mul_comm]
    · simp only [f, indicator_of_notMem (show r ∉ Iio η from hri), mul_zero,
        indicator_of_notMem (show r ∉ Ioo (0 : ℝ) η from fun h => hri h.2)]
  rw [integral_congr_ae hradeq, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hη.le, integral_pow]
  simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl,
    zero_pow (show n + 2 ≠ 0 by omega), sub_zero, Nat.cast_add, Nat.cast_one]
  ring

theorem radial_moment {η : ℝ} (hη : 0 < η) (n : ℕ) :
    Integrable (fun x : Plane => density η x * ‖x‖ ^ n) volume ∧
      (∫ x : Plane, density η x * ‖x‖ ^ n) = 2 * η ^ n / ((n : ℝ) + 2) := by
  refine ⟨integrable_radial_moment η n, ?_⟩
  have heq : (fun x : Plane => density η x * ‖x‖ ^ n) =
      (Metric.ball (0 : Plane) η).indicator (fun x => (Real.pi * η ^ 2)⁻¹ * ‖x‖ ^ n) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Plane) η <;> simp only [density, indicator, hx, ↓reduceIte, zero_mul]
  rw [heq, integral_indicator measurableSet_ball, integral_const_mul, (integral_norm_pow_ball hη n).2, pow_add]
  have hden : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hη.ne', Real.pi_ne_zero, hden]

/-- Exact even moments include k=0, the variance and the 24th moment. -/
theorem even_moment {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Integrable (fun x : Plane => density η x * ‖x‖ ^ (2 * k)) volume ∧
      (∫ x : Plane, density η x * ‖x‖ ^ (2 * k)) = η ^ (2 * k) / ((k : ℝ) + 1) := by
  have h := radial_moment hη (2 * k)
  refine ⟨h.1, h.2.trans ?_⟩
  push_cast
  have hden : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]

/-- The actual first moment is absolutely integrable and vanishes by
the genuine measure-preserving reflection, including at the origin. -/
theorem centroid (η : ℝ) :
    Integrable (fun x : Plane => density η x • x) volume ∧
      (∫ x : Plane, density η x • x) = 0 := by
  refine ⟨integrable_density_smul η continuous_id, ?_⟩
  have hchange := integral_neg_eq_self (fun x : Plane => density η x • x) (volume : Measure Plane)
  have hneg : (∫ x : Plane, density η (-x) • (-x)) = -(∫ x : Plane, density η x • x) := by
    simp_rw [density_neg, smul_neg]
    exact integral_neg _
  have heq := hneg.symm.trans hchange
  apply Complex.ext
  · have h := congrArg Complex.re heq
    simp only [Complex.neg_re] at h
    simp only [Complex.zero_re]
    linarith
  · have h := congrArg Complex.im heq
    simp only [Complex.neg_im] at h
    simp only [Complex.zero_im]
    linarith

theorem variance {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : Plane => density η x * ‖x - (∫ y : Plane, density η y • y)‖ ^ 2) volume ∧
      (∫ x : Plane, density η x * ‖x - (∫ y : Plane, density η y • y)‖ ^ 2) = η ^ 2 / 2 := by
  simpa only [(centroid η).2, sub_zero, Nat.mul_one, Nat.cast_one,
    show (1 : ℝ) + 1 = 2 by norm_num] using even_moment hη 1

theorem moment_twenty_four {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : Plane => density η x * ‖x‖ ^ 24) volume ∧
      (∫ x : Plane, density η x * ‖x‖ ^ 24) = η ^ 24 / 13 := by
  simpa only [Nat.reduceMul, Nat.cast_ofNat, show (12 : ℝ) + 1 = 13 by norm_num] using even_moment hη 12

/-- The exact extended norm, also covering the essential supremum.
Actual Lp membership was proved before using this finite-disk formula. -/
theorem eLpNorm_density {η : ℝ} (hη : 0 < η) {r : ℝ≥0∞} (hr : r ≠ 0) :
    eLpNorm (density η) r volume = ENNReal.ofReal ((Real.pi * η ^ 2)⁻¹) *
      volume (Metric.ball (0 : Plane) η) ^ (1 / r.toReal) := by
  have hb : volume (Metric.ball (0 : Plane) η) ≠ 0 :=
    (Metric.measure_ball_pos (volume : Measure Plane) (0 : Plane) hη).ne'
  change eLpNorm ((Metric.ball (0 : Plane) η).indicator (fun _ => (Real.pi * η ^ 2)⁻¹)) r volume = _
  rw [eLpNorm_indicator_const' measurableSet_ball hb hr, ← ofReal_norm,
    Real.norm_of_nonneg (by positivity)]

theorem eLpNorm_density_toReal {η : ℝ} (hη : 0 < η) {r : ℝ≥0∞} (hr : r ≠ 0) :
    (eLpNorm (density η) r volume).toReal = (Real.pi * η ^ 2)⁻¹ *
      (Real.pi * η ^ 2) ^ (1 / r.toReal) := by
  rw [eLpNorm_density hη hr, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity), volume_ball_toReal hη]

theorem eLpNorm_top {η : ℝ} (hη : 0 < η) :
    eLpNorm (density η) ⊤ volume = ENNReal.ofReal ((Real.pi * η ^ 2)⁻¹) := by
  rw [eLpNorm_density hη (by simp), ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]

end EulerLean.Patch.DiskDensity
