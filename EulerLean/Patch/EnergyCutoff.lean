import EulerLean.Foundation.Plane
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Actual scaled radial cutoffs for energy testing

One fixed smooth real profile is composed with the squared Euclidean
radius, then rescaled. Every radius uses the same profile, and one positive
derivative constant precedes all radii. The real norm square is smooth at
the origin. Fermat's theorem makes the derivative zero also at the inner
and outer annulus boundaries.

These are actual test functions, without an assumed energy identity,
integral limit or compact-test approximation property.
-/

noncomputable section

namespace EulerLean.Patch.EnergyCutoff

open Set Filter
open scoped Topology

def profile : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def base (x : Plane) : ℝ := profile (‖x‖ ^ 2)

def cutoff (R : ℝ) (x : Plane) : ℝ := base (R⁻¹ • x)

theorem contDiff_base : ContDiff ℝ (⊤ : ℕ∞) base :=
  profile.contDiff.comp (contDiff_norm_sq ℝ)

theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff R) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => R⁻¹ • x) := by fun_prop
  exact contDiff_base.comp hs

theorem nonneg (R : ℝ) (x : Plane) : 0 ≤ cutoff R x := profile.nonneg

theorem le_one (R : ℝ) (x : Plane) : cutoff R x ≤ 1 := profile.le_one

/-- Radiality follows from the actual squared-radius formula, rather
than from merely symmetric bump-function axioms. -/
theorem cutoff_eq_of_norm_eq (R : ℝ) {x y : Plane} (hxy : ‖x‖ = ‖y‖) :
    cutoff R x = cutoff R y := by
  simp only [cutoff, base, norm_smul, hxy]

theorem norm_rescale {R : ℝ} (hR : 0 < R) (x : Plane) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  ring

theorem one_of_norm_le {R : ℝ} (hR : 0 < R) {x : Plane} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  have hn : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_rescale hR]
    exact (div_le_one hR).mpr hx
  apply profile.one_of_mem_closedBall
  change ‖(‖R⁻¹ • x‖ ^ 2 : ℝ) - 0‖ ≤ 1
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (R⁻¹ • x)]

theorem zero_of_two_mul_le_norm {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : 2 * R ≤ ‖x‖) : cutoff R x = 0 := by
  have hn : 2 ≤ ‖R⁻¹ • x‖ := by
    rw [norm_rescale hR]
    exact (le_div_iff₀ hR).mpr hx
  apply profile.zero_of_le_dist
  change 4 ≤ dist (‖R⁻¹ • x‖ ^ 2 : ℝ) 0
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem support_base : Function.support base = Metric.ball (0 : Plane) 2 := by
  ext x
  change profile (‖x‖ ^ 2) ≠ 0 ↔ x ∈ Metric.ball (0 : Plane) 2
  rw [← Function.mem_support, profile.support_eq]
  change dist (‖x‖ ^ 2 : ℝ) 0 < 4 ↔ dist x 0 < 2
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

theorem support_cutoff {R : ℝ} (hR : 0 < R) :
    Function.support (cutoff R) = Metric.ball (0 : Plane) (2 * R) := by
  ext x
  change base (R⁻¹ • x) ≠ 0 ↔ x ∈ Metric.ball (0 : Plane) (2 * R)
  rw [← Function.mem_support, support_base]
  simp only [Metric.mem_ball, dist_zero_right]
  rw [norm_rescale hR]
  exact div_lt_iff₀ hR

theorem tsupport_cutoff {R : ℝ} (hR : 0 < R) :
    tsupport (cutoff R) = Metric.closedBall (0 : Plane) (2 * R) := by
  rw [tsupport, support_cutoff hR, closure_ball _ (by positivity : (2 * R : ℝ) ≠ 0)]

theorem hasCompactSupport_base : HasCompactSupport base := by
  rw [HasCompactSupport, tsupport, support_base, closure_ball _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact isCompact_closedBall _ _

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) := by
  rw [HasCompactSupport, tsupport_cutoff hR]
  exact isCompact_closedBall _ _

/-- The genuine derivative is obtained by the real chain rule for the
actual constant linear rescaling. -/
theorem fderiv_cutoff (R : ℝ) (x : Plane) :
    fderiv ℝ (cutoff R) x = (fderiv ℝ base (R⁻¹ • x)).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ Plane) := by
  exact (((contDiff_base.differentiable (by simp)) (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul R⁻¹)).fderiv

/-- One genuine positive constant works before every radius and point. -/
theorem exists_uniform_derivative_bound :
    ∃ C > 0, ∀ R : ℝ, 0 < R → ∀ x : Plane, ‖fderiv ℝ (cutoff R) x‖ ≤ C / R := by
  obtain ⟨B, hB⟩ := (hasCompactSupport_base.fderiv ℝ).exists_bound_of_continuous
    (contDiff_base.continuous_fderiv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B + 1, by linarith, ?_⟩
  intro R hR x
  have hscale : ‖R⁻¹ • ContinuousLinearMap.id ℝ Plane‖ = R⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ContinuousLinearMap.norm_id, mul_one]
  rw [fderiv_cutoff]
  calc
    _ ≤ ‖fderiv ℝ base (R⁻¹ • x)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ Plane‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (B + 1) * R⁻¹ := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_right ((hB _).trans (by linarith)) (inv_pos.mpr hR).le
    _ = (B + 1) / R := by rw [div_eq_mul_inv]

/-- Flatness on the whole inner closed ball, including its boundary. -/
theorem fderiv_eq_zero_of_norm_le {R : ℝ} (hR : 0 < R) {x : Plane} (hx : ‖x‖ ≤ R) :
    fderiv ℝ (cutoff R) x = 0 := by
  have hm : IsLocalMax (cutoff R) x := Eventually.of_forall fun y => by
    rw [one_of_norm_le hR hx]
    exact le_one R y
  exact hm.fderiv_eq_zero

/-- Flatness on the entire exterior, including the outer boundary. -/
theorem fderiv_eq_zero_of_two_mul_le_norm {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : 2 * R ≤ ‖x‖) : fderiv ℝ (cutoff R) x = 0 := by
  have hm : IsLocalMin (cutoff R) x := Eventually.of_forall fun y => by
    rw [zero_of_two_mul_le_norm hR hx]
    exact nonneg R y
  exact hm.fderiv_eq_zero

theorem support_fderiv_subset_annulus {R : ℝ} (hR : 0 < R) :
    Function.support (fderiv ℝ (cutoff R)) ⊆ {x : Plane | R < ‖x‖ ∧ ‖x‖ < 2 * R} := by
  intro x hx
  constructor
  · by_contra hn
    exact hx (fderiv_eq_zero_of_norm_le hR (le_of_not_gt hn))
  · by_contra hn
    exact hx (fderiv_eq_zero_of_two_mul_le_norm hR (le_of_not_gt hn))

theorem norm_gradient_eq_norm_fderiv (R : ℝ) (x : Plane) :
    ‖gradient (cutoff R) x‖ = ‖fderiv ℝ (cutoff R) x‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

theorem exists_uniform_gradient_bound :
    ∃ C > 0, ∀ R : ℝ, 0 < R → ∀ x : Plane, ‖gradient (cutoff R) x‖ ≤ C / R := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_derivative_bound
  exact ⟨C, hC, fun R hR x => (norm_gradient_eq_norm_fderiv R x).le.trans (hb R hR x)⟩

theorem gradient_eq_zero_of_norm_le {R : ℝ} (hR : 0 < R) {x : Plane} (hx : ‖x‖ ≤ R) :
    gradient (cutoff R) x = 0 := by
  unfold gradient
  rw [fderiv_eq_zero_of_norm_le hR hx, map_zero]

theorem gradient_eq_zero_of_two_mul_le_norm {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : 2 * R ≤ ‖x‖) : gradient (cutoff R) x = 0 := by
  unfold gradient
  rw [fderiv_eq_zero_of_two_mul_le_norm hR hx, map_zero]

end EulerLean.Patch.EnergyCutoff
