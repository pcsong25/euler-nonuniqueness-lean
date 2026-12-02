import EulerLean.Patch.RegularizedContour
import EulerLean.Patch.CircularLogFourier

/-!
# Genuine radial chord logarithms and their stationary boundary limit

Source: the singular boundary passage in (7.11), PDF p.82. The actual
identity |a*u-b*v|^2=(a-b)^2+a*b*|u-v|^2 for unit u,v gives a true lower
chord bound for positive radial profiles. Compact minima/maxima of the
ACTUAL profile supply all constants. The log is majorized by a fixed
constant plus the genuine unit-circle logarithm. Its poles lie in an
actual countable null preimage of the exponential map.

This proves actual scalar and tangent-weighted boundary integrability.
For ANY positive smoothing sequence tending to zero, the existing fixed
regularizedLog converges under a STATIONARY integrable majorant. Only the
smoothing parameter changes; the profile and observation angle stay fixed.
No boundary formula, moving-pole domination, contour dynamics or Fourier
coefficient value is assumed. The singular contour identity is separate.
-/

noncomputable section
namespace EulerLean.Patch.RadialChordLog
open Set Filter MeasureTheory Metric EulerLean.Euler LogPotentialGradient
open scoped Interval Topology

theorem norm_sub_smul_sq {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • u - b • v‖ ^ 2 = (a - b) ^ 2 + a * b * ‖u - v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, inner_smul_right, hu, hv]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, one_pow]
  ring

theorem chord_lower {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {m a b : ℝ} (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ b) :
    m * ‖u - v‖ ≤ ‖a • u - b • v‖ := by
  have hab : m * m ≤ a * b := mul_le_mul ha hb hm (hm.trans ha)
  have hs := mul_le_mul_of_nonneg_right hab (sq_nonneg ‖u - v‖)
  have he := norm_sub_smul_sq hu hv a b
  nlinarith [sq_nonneg (a - b), norm_nonneg (a • u - b • v),
    mul_nonneg hm (norm_nonneg (u - v))]

theorem abs_log_le {m c d B : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hlo : m * c ≤ d) (hhi : d ≤ B) :
    |Real.log d| ≤ |Real.log m| + |Real.log c| + |Real.log B| := by
  have hd : 0 < d := (mul_pos hm hc).trans_le hlo
  have hB : 0 < B := hd.trans_le hhi
  have hl := Real.log_le_log (mul_pos hm hc) hlo
  rw [Real.log_mul hm.ne' hc.ne'] at hl
  have hh := Real.log_le_log hd hhi
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log m), neg_abs_le (Real.log c), abs_nonneg (Real.log B)]
  · linarith [le_abs_self (Real.log B), abs_nonneg (Real.log m), abs_nonneg (Real.log c)]

theorem intervalIntegrable_unit_log (θ : ℝ) :
    IntervalIntegrable (fun β => Real.log ‖circleMap 0 1 θ - circleMap 0 1 β‖)
      volume (-Real.pi) Real.pi := by
  let f : ℝ → ℝ := fun β => Real.log ‖circleMap 0 1 β - circleMap 0 1 θ‖
  have hi : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    circleIntegrable_log_norm_sub_const (a := circleMap 0 1 θ) (c := 0) 1
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro β
    dsimp [f]
    rw [periodic_circleMap]
  have hii := hp.intervalIntegrable₀ Real.two_pi_pos.ne' hi (-Real.pi) Real.pi
  simpa only [f, norm_sub_rev] using hii

theorem ae_unit_chord_ne (θ : ℝ) :
    ∀ᵐ β : ℝ ∂(volume : Measure ℝ),
      circleMap 0 1 θ - circleMap 0 1 β ≠ 0 := by
  have hc := (countable_singleton (circleMap 0 1 θ)).preimage_circleMap 0 (by norm_num : (1 : ℝ) ≠ 0)
  filter_upwards [hc.ae_notMem (volume : Measure ℝ)] with β hβ
  apply sub_ne_zero.mpr
  exact (show circleMap 0 1 β ≠ circleMap 0 1 θ from hβ).symm

theorem norm_contour {R : ℝ → ℝ} (hpos : ∀ θ, 0 < R θ) (θ : ℝ) :
    ‖RadialDomain.contour R θ‖ = R θ := by
  rw [RadialDomain.contour, norm_smul, norm_kernelCircle_eq_abs]
  simp only [abs_one, mul_one, Real.norm_of_nonneg (hpos θ).le]

theorem exists_log_bound {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) (θ : ℝ) :
    ∃ C : ℝ, ∀ β ∈ Icc (-Real.pi) Real.pi,
      circleMap 0 1 θ - circleMap 0 1 β ≠ 0 →
      RadialDomain.contour R θ - RadialDomain.contour R β ≠ 0 ∧
      |Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖| ≤
        C + |Real.log ‖circleMap 0 1 θ - circleMap 0 1 β‖| := by
  have hI : (Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨lo, hlo, hmin⟩ := isCompact_Icc.exists_isMinOn hI hR.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := isCompact_Icc.exists_isMaxOn hI hR.continuousOn
  let m := min (R θ) (R lo)
  let B := R θ + R hi
  have hm : 0 < m := lt_min (hpos θ) (hpos lo)
  refine ⟨|Real.log m| + |Real.log B|, ?_⟩
  intro β hβ hc
  have hch := chord_lower (show ‖circleMap 0 1 θ‖ = 1 by simp)
    (show ‖circleMap 0 1 β‖ = 1 by simp) hm.le (min_le_left _ _)
    ((min_le_right _ _).trans (hmin hβ))
  have hcc : RadialDomain.contour R θ - RadialDomain.contour R β =
      R θ • circleMap 0 1 θ - R β • circleMap 0 1 β := by
    simp only [RadialDomain.contour, DiskVelocity.circleMap_eq_kernelCircle]
  rw [← hcc] at hch
  have hcp : 0 < ‖circleMap 0 1 θ - circleMap 0 1 β‖ := norm_pos_iff.mpr hc
  have hd : 0 < ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ :=
    (mul_pos hm hcp).trans_le hch
  have hupper : ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ ≤ B :=
    (norm_sub_le _ _).trans (by
      rw [norm_contour hpos, norm_contour hpos]
      have hh : R β ≤ R hi := hmax hβ
      exact add_le_add le_rfl hh)
  refine ⟨norm_pos_iff.mp hd, ?_⟩
  have hb := abs_log_le hm hcp hch hupper
  dsimp only [B] at hb
  dsimp only [B]
  linarith

theorem intervalIntegrable_contour_log {R : ℝ → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ)
    (θ : ℝ) :
    IntervalIntegrable (fun β => Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖)
      volume (-Real.pi) Real.pi := by
  obtain ⟨C, hC⟩ := exists_log_bound hR hpos θ
  have hu := (intervalIntegrable_unit_log θ).norm
  have hmaj := (show IntervalIntegrable (fun _ : ℝ => C) volume (-Real.pi) Real.pi from
    intervalIntegrable_const).add hu
  have hcZ : Continuous (RadialDomain.contour R) := by
    exact hR.smul (continuous_kernelCircle 1)
  have hm : AEStronglyMeasurable (fun β =>
      Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖) volume :=
    (Real.measurable_log.comp ((continuous_const.sub hcZ).norm.measurable)).aestronglyMeasurable
  apply hmaj.mono_fun' hm.restrict
  have hperiod : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [uIoc_of_le hperiod]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_unit_chord_ne θ)] with β hβ hc
  simpa only [Real.norm_eq_abs] using (hC β ⟨hβ.1.le, hβ.2⟩ hc).2

theorem intervalIntegrable_boundary {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (hpos : ∀ θ, 0 < R θ) (θ : ℝ) :
    IntervalIntegrable (fun β => Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ •
      deriv (RadialDomain.contour R) β) volume (-Real.pi) Real.pi :=
  (intervalIntegrable_contour_log hR.continuous hpos θ).smul_continuousOn
    (RadialDomain.contDiff_contour hR).continuous_deriv_one.continuousOn

theorem tendsto_boundary_integral {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (hpos : ∀ θ, 0 < R θ) (θ : ℝ) {ε : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ β in -Real.pi..Real.pi,
      regularizedLog (ε n) (RadialDomain.contour R θ - RadialDomain.contour R β) •
        deriv (RadialDomain.contour R) β) atTop
      (𝓝 (∫ β in -Real.pi..Real.pi,
        Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ •
          deriv (RadialDomain.contour R) β)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcZ := RadialDomain.contDiff_contour hR
  have hlog := intervalIntegrable_contour_log hR.continuous hpos θ
  let d : ℝ → Plane := fun β => RadialDomain.contour R θ - RadialDomain.contour R β
  let M : ℝ → ℝ := fun β => (|Real.log ‖d β‖| + Real.log 2 / 2) * ‖deriv (RadialDomain.contour R) β‖
  have hiM : IntervalIntegrable M volume (-Real.pi) Real.pi :=
    (hlog.norm.add intervalIntegrable_const).mul_continuousOn hcZ.continuous_deriv_one.norm.continuousOn
  obtain ⟨C, hC⟩ := exists_log_bound hR.continuous hpos θ
  have hne : ∀ᵐ β : ℝ ∂((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)), d β ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_unit_chord_ne θ)] with β hβ hc
    exact (hC β ⟨hβ.1.le, hβ.2⟩ hc).1
  simp_rw [intervalIntegral.integral_of_le hpi]
  apply tendsto_integral_filter_of_dominated_convergence M
  · exact Eventually.of_forall fun n =>
      ((((contDiff_regularizedLog (hεpos n)).continuous.comp
        (continuous_const.sub hcZ.continuous)).smul hcZ.continuous_deriv_one).aestronglyMeasurable.restrict)
  · filter_upwards [hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    filter_upwards [hne] with β hb
    have h := abs_regularizedLog_le (hεpos n) hn.le hb
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hiM
  · filter_upwards [hne] with β hb
    exact (tendsto_regularizedLog hε hb).smul tendsto_const_nhds

end EulerLean.Patch.RadialChordLog
