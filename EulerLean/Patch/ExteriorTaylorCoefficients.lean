import EulerLean.Patch.ExteriorComplexAnalytic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr

/-!
# Genuine antiholomorphic Taylor coefficients of the exterior velocity

Source PDF p.85. Coefficients are defined from actual complex derivatives
of the conjugate-output velocity. Real differentiability and actual zero
divergence/curl prove the holomorphic hypothesis of the primary Taylor
theorem, and conjugating its genuine HasSum gives the actual velocity.
The Jacobian Cauchy bound proves the coefficient estimates; no expansion
or analytic coefficient bound is supplied as an input.

The normalized coefficients have the source factor eta^(n+1). Their
weighted positive-mode sum is genuinely summable before it is bounded.
Time variation along the actual centroid remains separate.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorTaylorCoefficients
open Set Metric Euler.PlanarDivCurl Euler.PlanarConvection ExteriorComplexAnalytic

def coefficient (V : Plane → Plane) (b : Plane) (n : ℕ) : ℂ :=
  star (iteratedDeriv n (fun z => star (V z)) b) / (n.factorial : ℂ)

theorem coefficient_zero (V : Plane → Plane) (b : Plane) : coefficient V b 0 = V b := by
  simp [coefficient]

theorem hasSum_antiholomorphic {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, curlMap (fderiv ℝ V x) = 0)
    {b z : Plane} {R : ℝ} (hball : closedBall b R ⊆ S) (hz : ‖z‖ < R) :
    HasSum (fun n => coefficient V b n * (star z) ^ n) (V (b + z)) := by
  have hd := (differentiableOn_conjugate hS hV hdiv hcurl).mono
    (ball_subset_closedBall.trans hball)
  have hm : b + z ∈ ball b R := by simpa only [mem_ball_iff_norm, add_sub_cancel_left] using hz
  have hh := Complex.hasSum_taylorSeries_on_ball hd hm
  have hc := (Complex.hasSum_conj').mpr hh
  simpa only [coefficient, smul_eq_mul, add_sub_cancel_left, Complex.star_def,
    map_mul, map_inv₀, map_pow, map_natCast, starRingEnd_self_apply,
    div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hc

theorem hasSum_centered {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, curlMap (fderiv ℝ V x) = 0)
    {b z : Plane} {R : ℝ} (hball : closedBall b R ⊆ S) (hz : ‖z‖ < R) :
    HasSum (fun n => coefficient V b (n + 1) * (star z) ^ (n + 1)) (V (b + z) - V b) := by
  have hh := (hasSum_nat_add_iff' 1).mpr (hasSum_antiholomorphic hS hV hdiv hcurl hball hz)
  simpa only [Finset.sum_range_one, coefficient_zero, pow_zero, mul_one] using hh

theorem coefficient_bound {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, curlMap (fderiv ℝ V x) = 0)
    {b : Plane} {R A : ℝ} (hR : 0 < R) (hball : closedBall b R ⊆ S)
    (hA : ∀ x ∈ sphere b R, ‖fderiv ℝ V x‖ ≤ A) (n : ℕ) :
    (n + 1 : ℝ) * ‖coefficient V b (n + 1)‖ ≤ A / R ^ n := by
  have hc := norm_iteratedDeriv_deriv_le hS hV hdiv hcurl hR hball hA n
  rw [← iteratedDeriv_succ'] at hc
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hs : (0 : ℝ) < n + 1 := by positivity
  have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * n.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ = ‖iteratedDeriv (n + 1) (fun z => star (V z)) b‖ / (n.factorial : ℝ) := by
      simp only [coefficient, norm_div, norm_star, Complex.norm_natCast, hfac]
      field_simp
    _ ≤ ((n.factorial : ℝ) * A / R ^ n) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hc hf.le
    _ = _ := by field_simp

def normalizedCoefficient (η : ℝ) (V : Plane → Plane) (b : Plane) (n : ℕ) : ℂ :=
  (η : ℂ) ^ (n + 1) * coefficient V b n

theorem normalizedCoefficient_succ (η : ℝ) (V : Plane → Plane) (b : Plane) (n : ℕ) :
    normalizedCoefficient η V b (n + 1) = (η : ℂ) ^ (n + 2) * coefficient V b (n + 1) := rfl

theorem normalized_coefficient_sum {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, curlMap (fderiv ℝ V x) = 0)
    {b : Plane} {R A η : ℝ} (hR : 0 < R) (hball : closedBall b R ⊆ S)
    (hA : ∀ x ∈ sphere b R, ‖fderiv ℝ V x‖ ≤ A)
    (hη : 0 < η) (hηR : η ≤ R / 4) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) * ‖normalizedCoefficient η V b (n + 1)‖) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) * ‖normalizedCoefficient η V b (n + 1)‖) ≤ 4 * A * η ^ 2 := by
  have ha0 : 0 ≤ A := (norm_nonneg (coefficient V b 1)).trans
    (by simpa only [Nat.zero_add, Nat.cast_zero, zero_add, one_mul, pow_zero, div_one] using
      coefficient_bound hS hV hdiv hcurl hR hball hA 0)
  have hdrop (n : ℕ) : ‖coefficient V b (n + 1)‖ ≤ A / R ^ n := by
    apply (le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      (coefficient_bound hS hV hdiv hcurl hR hball hA n)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hratio0 : 0 ≤ 2 * η / R := div_nonneg (by positivity) hR.le
  have hratio : 2 * η / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
  have hpoint (n : ℕ) : (2 : ℝ) ^ (n + 1) * ‖normalizedCoefficient η V b (n + 1)‖ ≤
      (2 * A * η ^ 2) * (1 / 2 : ℝ) ^ n := by
    rw [normalizedCoefficient, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le]
    calc
      _ ≤ (2 : ℝ) ^ (n + 1) * (η ^ (n + 1 + 1) * (A / R ^ n)) := by gcongr; exact hdrop n
      _ = (2 * A * η ^ 2) * (2 * η / R) ^ n := by
        simp only [mul_pow, pow_succ, div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio0 hratio n) (by positivity)
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum := (hgeo.mul_left (2 * A * η ^ 2)).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (norm_nonneg _)) hpoint
  refine ⟨hsum, (Summable.tsum_le_tsum hpoint hsum (hgeo.mul_left _)).trans_eq ?_⟩
  rw [hgeo.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring

end EulerLean.Patch.ExteriorTaylorCoefficients
