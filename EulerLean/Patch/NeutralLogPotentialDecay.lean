import EulerLean.Patch.LogPotentialGradient
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual neutral logarithmic-potential decay

Source: Section 7.1, manuscript page 76. Zero mass cancels the constant
logarithm only after both integrands are genuinely absolutely integrable.
The actual scalar log difference is bounded by the mean-value theorem on
positive radii. This gives potential decay of order 1/norm(x), distinct
from the inverse-square decay of the neutral canonical velocity.

No kinetic/log-energy integration-by-parts identity or global L2
membership of the potential is asserted.
-/

noncomputable section

namespace EulerLean.Patch.NeutralLogPotentialDecay

open Set Filter MeasureTheory Euler LogEnergyIntegrability LogPotentialGradient
open scoped ENNReal Topology

/-- The genuine mean-value theorem on the positive half-line, with the
actual log derivative bounded by the reciprocal lower radius. -/
theorem abs_log_sub_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ m⁻¹ * |a - b| := by
  have hd (s : ℝ) (hs : s ∈ Ici m) :
      HasDerivWithinAt Real.log s⁻¹ (Ici m) s :=
    (Real.hasDerivAt_log (hm.trans_le hs).ne').hasDerivWithinAt
  have hbound (s : ℝ) (hs : s ∈ Ici m) : ‖s⁻¹‖ ≤ m⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hm.trans_le hs))]
    simpa only [one_div] using one_div_le_one_div_of_le hm hs
  simpa only [Real.norm_eq_abs] using
    (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound hb ha

/-- The log difference is controlled along strictly positive radii.
The half-radius clearance is derived from the true triangle inequality. -/
theorem abs_logKernel_difference_far {R : ℝ} {x y : Plane}
    (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ R) (hR : 2 * R ≤ ‖x‖) :
    |logKernel (x - y) - logKernel x| ≤ 2 * R / ‖x‖ := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hhalf : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith
  have hb : ‖x‖ / 2 ≤ ‖x‖ := by linarith
  have hlog := abs_log_sub_le (half_pos hx) hhalf hb
  have hnorm : |‖x - y‖ - ‖x‖| ≤ R := by
    have hn := abs_norm_sub_norm_le (x - y) x
    have heq : x - y - x = -y := by abel
    rw [heq, norm_neg] at hn
    exact hn.trans hy
  change |Real.log ‖x - y‖ - Real.log ‖x‖| ≤ _
  exact hlog.trans ((mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (half_pos hx).le)).trans_eq
    (by field_simp))

/-- Original, constant and difference integrands are all genuinely
integrable before the zero-mass cancellation. -/
theorem potential_eq_integral_difference {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (hzero : (∫ y : Plane, ω y) = 0) (x : Plane) :
    Integrable (fun y : Plane => ω y * (logKernel (x - y) - logKernel x)) volume ∧
      potential ω x = ∫ y : Plane, ω y * (logKernel (x - y) - logKernel x) := by
  have hi := integrable_potential h1 hTop hsupport x
  have hc := (memLp_one_iff_integrable.mp h1).mul_const (logKernel x)
  have hd : Integrable (fun y : Plane => ω y * (logKernel (x - y) - logKernel x)) volume := by
    convert! hi.sub hc using 1
    funext y
    simp only [Pi.sub_apply, mul_sub]
  refine ⟨hd, ?_⟩
  have heq : (∫ y : Plane, ω y * (logKernel (x - y) - logKernel x)) = potential ω x := by
    simp_rw [mul_sub]
    rw [integral_sub hi hc, integral_mul_const, hzero, zero_mul, sub_zero]
    rfl
  exact heq.symm

/-- Actual neutral potential decay at each far observation point, with
the manuscript's unnormalized logarithm and exact coefficient two. -/
theorem abs_potential_le_far {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (hzero : (∫ y : Plane, ω y) = 0) {x : Plane}
    (hx : 0 < ‖x‖) (hR : 2 * R ≤ ‖x‖) :
    |potential ω x| ≤ 2 * R * (eLpNorm ω 1 volume).toReal / ‖x‖ := by
  have hd := potential_eq_integral_difference h1 hTop hsupport hzero x
  have hb : ∀ᵐ y ∂(volume : Measure Plane),
      ‖ω y * (logKernel (x - y) - logKernel x)‖ ≤ (2 * R / ‖x‖) * ‖ω y‖ := by
    filter_upwards [hsupport] with y hy
    by_cases hy0 : ω y = 0
    · simp only [hy0, zero_mul, norm_zero, mul_zero, le_refl]
    have hyR : ‖y‖ ≤ R := by
      by_contra hn
      exact hy0 (hy (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn))
    rw [norm_mul, Real.norm_eq_abs (logKernel _ - logKernel _)]
    exact (mul_le_mul_of_nonneg_left (abs_logKernel_difference_far hx hyR hR)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw [hd.2, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y : Plane, (2 * R / ‖x‖) * ‖ω y‖ :=
      norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp h1).norm.const_mul _) hb
    _ = _ := by rw [integral_const_mul, integral_norm_vorticity_eq_eLpNorm_one_toReal h1]; ring

/-- Enlarging to max(R,0) covers empty and zero-radius support balls
without an added positive-radius hypothesis or a negative decay constant. -/
theorem abs_potential_le_far_max {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (hzero : (∫ y : Plane, ω y) = 0) {x : Plane}
    (hx : 0 < ‖x‖) (hR : 2 * max R 0 ≤ ‖x‖) :
    |potential ω x| ≤ 2 * max R 0 * (eLpNorm ω 1 volume).toReal / ‖x‖ := by
  have hs : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (0 : Plane) (max R 0) → ω y = 0 := by
    filter_upwards [hsupport] with y hy
    exact fun hn => hy (fun hin => hn (Metric.closedBall_subset_closedBall (le_max_left _ _) hin))
  exact abs_potential_le_far h1 hTop hs hzero hx hR

/-- The decay is uniform outside one sufficiently large ball, with the
radius chosen before the observation point. Zero norms and R≤0 are covered. -/
theorem exists_uniform_tail {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (hzero : (∫ y : Plane, ω y) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ S > 0, ∀ x : Plane, S ≤ ‖x‖ → |potential ω x| < η := by
  let C := 2 * max R 0 * (eLpNorm ω 1 volume).toReal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let S := max (2 * max R 0) (C / η + 1)
  have hS : 0 < S := (show 0 < C / η + 1 by positivity).trans_le (le_max_right _ _)
  refine ⟨S, hS, ?_⟩
  intro x hx
  have hxp := hS.trans_le hx
  have hfar := abs_potential_le_far_max h1 hTop hsupport hzero hxp ((le_max_left _ _).trans hx)
  apply hfar.trans_lt
  change C / ‖x‖ < η
  apply (div_lt_iff₀ hxp).mpr
  have heq : C / η * η = C := div_mul_cancel₀ C hη.ne'
  have hlarge : C / η + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hmul := mul_le_mul_of_nonneg_right hlarge hη.le
  nlinarith

/-- The actual proved C1 potential supplies a genuine finite bound on
each finite ball. This is not a potential-boundedness hypothesis and
does not assert global L2 membership. Neutrality is unnecessary here. -/
theorem exists_bound_on_closedBall {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (S : ℝ) : ∃ C > 0, ∀ x ∈ Metric.closedBall (0 : Plane) S, |potential ω x| ≤ C := by
  have hc := (contDiff_one_potential h1 hTop hsupport).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) S).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  rw [← Real.norm_eq_abs]
  exact (hC x hx).trans (by linarith [le_max_left C 0])

end EulerLean.Patch.NeutralLogPotentialDecay
