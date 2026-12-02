import EulerLean.Patch.WienerTimeCompactness
import Mathlib.Tactic

/-!
# Actual angular C1 limits, uniformly in time

Source PDF p.86. A genuine order-one Wiener coefficient norm controls the
actual reconstructed circle function AND its actual angular derivative,
with operator bound one independent of the angular point. Every required
coefficient and frequency-weighted series is proved summable before the
C1 statements, differentiation and derivative subtraction are used.

Consequently uniform convergence in the order-one coefficient space gives
uniform convergence of functions and angular derivatives on the entire
product of the parameter set with REAL angles. The radius restriction
identity preserves the physical Fourier coefficients, so these are the
literal functions associated to the larger-radius input sequences.

The final theorem invokes `WienerTimeCompactness` on actual interval paths
with genuine derivative norm bounds and initial norm bounds. It therefore
constructs ONE actual subsequence and limit for all times AND all angles;
no subsequence or convergence property is supplied as a hypothesis there.
The limit is Lipschitz in time as a coefficient path and C1 in ANGLE on
every time slice. A time derivative of the limit is not asserted. Actual
Galerkin equations, convergence of their nonlinear right sides and an
analytic contour evolution remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.WienerTimeFourierLimit
open Set Filter Metric WeightedWienerSpace CircularMultiplier FourierReconstruction
open FourierAngularDerivative FourierAnalyticTail WienerRadiusRestriction WienerTimeCompactness
open scoped Topology NNReal BoundedContinuousFunction
local notation "E" => Space ℤ

theorem coefficients_sub (w : ℤ → ℝ) (x y : E) :
    coefficients w (x - y) = coefficients w x - coefficients w y := by
  funext m
  exact (coefficientCLM w m).map_sub x y

theorem reconstruct_sub {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) :
    reconstruct (f - g) = reconstruct f - reconstruct g := by
  simp only [reconstruct, Pi.sub_apply]
  convert! (summable_series hf).tsum_sub (summable_series hg) using 1
  apply tsum_congr
  intro m
  exact sub_smul (f m) (g m) (fourier m)

theorem angular_coefficients_sub {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : E) :
    angular (coefficients (weight ρ 1) (x - y)) = fun θ =>
      angular (coefficients (weight ρ 1) x) θ - angular (coefficients (weight ρ 1) y) θ := by
  have hx := coefficient_C1_summability hρ x
  have hy := coefficient_C1_summability hρ y
  funext θ
  simp only [angular, coefficients_sub, reconstruct_sub hx.1 hy.1, ContinuousMap.sub_apply]

theorem norm_angular_difference_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : E) (θ : ℝ) :
    ‖angular (coefficients (weight ρ 1) x) θ - angular (coefficients (weight ρ 1) y) θ‖ ≤ ‖x - y‖ ∧
      ‖deriv (angular (coefficients (weight ρ 1) x)) θ -
        deriv (angular (coefficients (weight ρ 1) y)) θ‖ ≤ ‖x - y‖ := by
  have hx := coefficient_C1_summability hρ x
  have hy := coefficient_C1_summability hρ y
  have hdX := (hasDerivAt_angular hx.1 hx.2 θ).differentiableAt
  have hdY := (hasDerivAt_angular hy.1 hy.2 θ).differentiableAt
  have hb := coefficient_C1_bounds hρ (x - y) θ
  have heq := angular_coefficients_sub hρ x y
  refine ⟨?_, ?_⟩
  · simpa only [heq] using hb.2.1
  · simpa only [heq, deriv_fun_sub hdX hdY] using hb.2.2

theorem uniform_angular_and_derivative {α ι : Type*} {l : Filter ι} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {F : ι → α → E} {z : α → E} (hu : TendstoUniformly F z l) :
    (∀ a, ContDiff ℝ 1 (angular (coefficients (weight ρ 1) (z a)))) ∧
      TendstoUniformly (fun i (p : α × ℝ) => angular (coefficients (weight ρ 1) (F i p.1)) p.2)
        (fun p => angular (coefficients (weight ρ 1) (z p.1)) p.2) l ∧
      TendstoUniformly (fun i (p : α × ℝ) => deriv (angular (coefficients (weight ρ 1) (F i p.1))) p.2)
        (fun p => deriv (angular (coefficients (weight ρ 1) (z p.1))) p.2) l := by
  have hu' := Metric.tendstoUniformly_iff.mp hu
  refine ⟨fun a => (coefficient_C1_bounds hρ (z a) 0).1, ?_, ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hu' ε hε] with i hi
    intro p
    have hb := (norm_angular_difference_le hρ (z p.1) (F i p.1) p.2).1
    exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hb) (hi p.1)
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hu' ε hε] with i hi
    intro p
    have hb := (norm_angular_difference_le hρ (z p.1) (F i p.1) p.2).2
    exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hb) (hi p.1)

theorem uniform_physical_angular_and_derivative {ρ σ T : ℝ}
    (hρ : 0 ≤ ρ) (h : ρ ≤ σ) {g : ℕ → ℝ → E} {φ : ℕ → ℕ} {z : Time T →ᵇ E}
    (hu : TendstoUniformly (fun n (t : Time T) => radiusOperator h 1 (g (φ n) t)) z atTop) :
    (∀ t, ContDiff ℝ 1 (angular (coefficients (weight ρ 1) (z t)))) ∧
      TendstoUniformly (fun n (p : Time T × ℝ) => angular (coefficients (weight σ 1) (g (φ n) p.1)) p.2)
        (fun p => angular (coefficients (weight ρ 1) (z p.1)) p.2) atTop ∧
      TendstoUniformly (fun n (p : Time T × ℝ) => deriv (angular (coefficients (weight σ 1) (g (φ n) p.1))) p.2)
        (fun p => deriv (angular (coefficients (weight ρ 1) (z p.1))) p.2) atTop := by
  have heq (n : ℕ) (t : Time T) : coefficients (weight ρ 1) (radiusOperator h 1 (g (φ n) t)) =
      coefficients (weight σ 1) (g (φ n) t) := physical_coefficients_radiusOperator h 1 (g (φ n) t)
  simpa only [heq] using uniform_angular_and_derivative hρ hu

theorem exists_uniform_C1_subsequence {ρ σ T M : ℝ} (hρ : 0 ≤ ρ) (h : ρ < σ)
    (hT : 0 ≤ T) (L : ℝ≥0) (g dg : ℕ → ℝ → E)
    (hd : ∀ n t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (g n) (dg n t) (Icc (0 : ℝ) T) t)
    (hL : ∀ n t, t ∈ Icc (0 : ℝ) T → ‖dg n t‖ ≤ L)
    (h0 : ∀ n, ‖g n 0‖ ≤ M) :
    ∃ z : Time T →ᵇ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ LipschitzWith L z ∧
      (∀ t, ‖z t‖ ≤ M + L * T) ∧
      (∀ t, ContDiff ℝ 1 (angular (coefficients (weight ρ 1) (z t)))) ∧
      TendstoUniformly (fun n (p : Time T × ℝ) => angular (coefficients (weight σ 1) (g (φ n) p.1)) p.2)
        (fun p => angular (coefficients (weight ρ 1) (z p.1)) p.2) atTop ∧
      TendstoUniformly (fun n (p : Time T × ℝ) => deriv (angular (coefficients (weight σ 1) (g (φ n) p.1))) p.2)
        (fun p => deriv (angular (coefficients (weight ρ 1) (z p.1))) p.2) atTop := by
  obtain ⟨z, φ, hφ, hLip, hNorm, _, _, hu⟩ :=
    exists_uniformly_convergent_subsequence h 1 hT L g dg hd hL h0
  have hf := uniform_physical_angular_and_derivative hρ h.le hu
  exact ⟨z, φ, hφ, hLip, hNorm, hf.1, hf.2.1, hf.2.2⟩

end EulerLean.Patch.WienerTimeFourierLimit
