import EulerLean.Patch.WienerRadiusCompact
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Genuine compact derivative gain across analytic radii

Source PDF p.86 uses an order-one bound at radius sigma to obtain compact
order-two control at rho<sigma. This module constructs the ACTUAL mixed-
order continuous linear map. Its coordinate multiplier is exactly
`weight rho (k+1) m / weight sigma k m`, and physical Fourier coefficients
are preserved. The norm is at most `1 + (sigma-rho)^(-1)` for EVERY order k.

The bound follows from the genuine scalar exponential estimate, not an
assumed coefficient multiplier inequality. A scalar multiple of the already
constructed positive-weight restriction map supplies the actual linear map.
Its target weighted summability is proved before the norm bound. A raw
coefficient version requires genuine input weighted summability first.

Actual finite-frequency projections approximate this map in OPERATOR NORM:
the already proved weighted derivative-gain tail theorem supplies one cutoff
before ALL inputs. Each approximant is genuinely compact, so the primary
norm-limit theorem proves compactness and compact closure of images of
bounded closed balls. In particular k=1 gives W(sigma,1) to W(rho,2), with
no stronger input order-two bound.

No time-path derivative bound, Galerkin equation, nonlinear right-side
convergence or contour evolution is supplied or asserted here.
-/

noncomputable section
namespace EulerLean.Patch.WienerDerivativeGain
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open FourierAnalyticTail WienerRadiusCompact WienerProjections
open scoped Topology
local notation "E" => Space ℤ

def gainConstant (ρ σ : ℝ) : ℝ := 1 + (σ - ρ)⁻¹

theorem gainConstant_pos {ρ σ : ℝ} (h : ρ < σ) : 0 < gainConstant ρ σ := by
  unfold gainConstant
  positivity

theorem linear_exp_neg_bound {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-δ * x) ≤ 1 + δ⁻¹ := by
  have h0 : Real.exp (-δ * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hx)
  have h1 : δ * (x * Real.exp (-δ * x)) ≤ 1 := by
    calc
      _ = (δ * x) * Real.exp (-(δ * x)) := by rw [neg_mul]; ring
      _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hx' : x * Real.exp (-δ * x) ≤ δ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hδ).mpr
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h1
  calc
    _ = Real.exp (-δ * x) + x * Real.exp (-δ * x) := by ring
    _ ≤ _ := add_le_add h0 hx'

theorem weight_ratio_le {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (m : ℤ) :
    weight ρ (k + 1) m / weight σ k m ≤ gainConstant ρ σ := by
  rw [weight_gain_ratio]
  simpa only [gainConstant, neg_sub] using
    linear_exp_neg_bound (sub_pos.mpr h) (abs_nonneg (m : ℝ))

theorem normalized_weight_pos {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (m : ℤ) :
    0 < weight ρ (k + 1) m / gainConstant ρ σ :=
  div_pos (weight_pos ρ (k + 1) m) (gainConstant_pos h)

theorem normalized_weight_le {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (m : ℤ) :
    weight ρ (k + 1) m / gainConstant ρ σ ≤ weight σ k m := by
  apply (div_le_iff₀ (gainConstant_pos h)).mpr
  simpa only [mul_comm] using (div_le_iff₀ (weight_pos σ k m)).mp (weight_ratio_le h k m)

def operator {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) : E →L[ℂ] E :=
  (gainConstant ρ σ : ℂ) • WienerRadiusRestriction.operator
    (normalized_weight_pos h k) (weight_pos σ k) (normalized_weight_le h k)

theorem operator_apply {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (g : E) (m : ℤ) :
    operator h k g m = ((weight ρ (k + 1) m / weight σ k m : ℝ) : ℂ) * g m := by
  change (gainConstant ρ σ : ℂ) *
    (((weight ρ (k + 1) m / gainConstant ρ σ / weight σ k m : ℝ) : ℂ) * g m) = _
  push_cast
  field_simp [(gainConstant_pos h).ne']

theorem norm_operator_le {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) : ‖operator h k‖ ≤ gainConstant ρ σ := by
  rw [operator, norm_smul, Complex.norm_real, Real.norm_of_nonneg (gainConstant_pos h).le]
  exact mul_le_of_le_one_right (gainConstant_pos h).le
    (WienerRadiusRestriction.norm_operator_le _ _ _)

theorem physical_coefficients_operator {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (g : E) :
    coefficients (weight ρ (k + 1)) (operator h k g) = coefficients (weight σ k) g := by
  funext m
  simp only [coefficients, operator_apply, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (weight_pos ρ (k + 1) m).ne',
    Complex.ofReal_ne_zero.mpr (weight_pos σ k m).ne']

theorem output_weighted_summability {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (g : E) :
    Summable (fun m => weight ρ (k + 1) m * ‖coefficients (weight σ k) g m‖) ∧
      wienerNorm ρ (k + 1) (coefficients (weight σ k) g) ≤ gainConstant ρ σ * ‖g‖ := by
  have hs := summable_coefficients (weight_pos ρ (k + 1)) (operator h k g)
  rw [physical_coefficients_operator] at hs
  refine ⟨hs, ?_⟩
  rw [← physical_coefficients_operator h k g, ← norm_eq_wienerNorm]
  exact ((operator h k).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_operator_le h k) (norm_nonneg _))

theorem weighted_bound {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight σ k m * ‖f m‖)) :
    Summable (fun m => weight ρ (k + 1) m * ‖f m‖) ∧
      wienerNorm ρ (k + 1) f ≤ gainConstant ρ σ * wienerNorm σ k f := by
  let g : E := ofCoefficients (weight_pos σ k) f hf
  have hc : coefficients (weight σ k) g = f := coefficients_ofCoefficients _ _ _
  have hn : ‖g‖ = wienerNorm σ k f := by rw [norm_eq_wienerNorm, hc]
  have hh := output_weighted_summability h k g
  rw [hc, hn] at hh
  exact hh

def approximation {ρ σ : ℝ} (h : ρ < σ) (k N : ℕ) : E →L[ℂ] E :=
  (finiteProjection (frequencySet N)).comp (operator h k)

theorem isCompactOperator_approximation {ρ σ : ℝ} (h : ρ < σ) (k N : ℕ) :
    IsCompactOperator (approximation h k N) :=
  (isCompactOperator_finiteProjection (frequencySet N)).comp_clm (operator h k)

theorem difference_apply {ρ σ : ℝ} (h : ρ < σ) (k N : ℕ) (g : E) :
    (operator h k - approximation h k N) g =
      mask (frequencySet N : Set ℤ)ᶜ (operator h k g) := by
  have hh := mask_compl_add (frequencySet N : Set ℤ) (operator h k g)
  change operator h k g - finiteProjection (frequencySet N) (operator h k g) = _
  rw [finiteProjection_eq_mask, WienerProjections.operator_apply]
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hh.symm)

theorem eventually_norm_difference_le {ρ σ ε : ℝ} (h : ρ < σ) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖operator h k - approximation h k N‖ ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := weighted_order_gain_tail h hε k
  apply eventually_atTop.mpr
  refine ⟨N₀, fun N hN => ?_⟩
  apply (operator h k - approximation h k N).opNorm_le_bound hε.le
  intro g
  have hb := hN₀ N hN (coefficients (weight σ k) g)
    (summable_coefficients (weight_pos σ k) g)
  rw [difference_apply, norm_eq_weighted_sum (weight_pos ρ (k + 1))
    (mask (frequencySet N : Set ℤ)ᶜ (operator h k g)), coefficients_mask, physical_coefficients_operator]
  have hb' := hb.2.trans_eq (congrArg (fun a : ℝ => ε * a) (norm_eq_wienerNorm σ k g).symm)
  simpa only [wienerNorm, tailCoefficients] using! hb'

theorem tendsto_approximation {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) :
    Tendsto (approximation h k) atTop (𝓝 (operator h k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_norm_difference_le h k (half_pos hε)] with N hN
  simpa only [dist_zero_right, norm_norm, norm_sub_rev] using hN.trans_lt (half_lt_self hε)

theorem isCompactOperator_operator {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) :
    IsCompactOperator (operator h k) :=
  isCompactOperator_of_tendsto (tendsto_approximation h k)
    (Eventually.of_forall (isCompactOperator_approximation h k))

theorem isCompact_closure_image_closedBall {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (M : ℝ) :
    IsCompact (closure ((operator h k) '' closedBall (0 : E) M)) :=
  (isCompactOperator_operator h k).isCompact_closure_image_closedBall M

end EulerLean.Patch.WienerDerivativeGain
