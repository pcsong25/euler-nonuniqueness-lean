import EulerLean.Vortex.Outgoing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantitative radial growth on the outgoing branch

Source: Proposition2.2, PDF p.15: a uniform positive lower and upper bound
for `(sqrt R)'` beyond the fixed outgoing section. The actual complex-field
link is retained below. These estimates do not themselves construct a global
orbit or assert a section-crossing time.
-/

noncomputable section

namespace EulerLean.Vortex.Outgoing

/-- The actual square-root radius speed from the radial equation(2.12). -/
def sqrtSpeed (r : ℝ) : ℝ := g r / (2 * Real.sqrt r)

theorem sqrtSpeed_factorization {r : ℝ} (hr : 0 < r) :
    sqrtSpeed r = (Real.sqrt (1 + r ^ 2) / r) * ((r - 1) / r) *
      (Real.sqrt (2 * r - 1) / Real.sqrt r) := by
  unfold sqrtSpeed g
  have hs := ne_of_gt (Real.sqrt_pos.mpr hr)
  field_simp

/-- Explicit absolute constants suffice on the entire region R≥2. -/
theorem sqrtSpeed_bounds {r : ℝ} (hr : 2 ≤ r) : 1 / 2 ≤ sqrtSpeed r ∧ sqrtSpeed r ≤ 2 := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs2 := Real.sq_sqrt hr0.le
  have hc0 := Real.sqrt_nonneg (2 * r - 1)
  have hc2 := Real.sq_sqrt (show 0 ≤ 2 * r - 1 by linarith)
  have hS0 := Real.sqrt_nonneg (1 + r ^ 2)
  have hS2 := Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)
  have hSlo : r ≤ Real.sqrt (1 + r ^ 2) := by nlinarith
  have hShi : Real.sqrt (1 + r ^ 2) ≤ 5 / 4 * r := by nlinarith [sq_nonneg (r - 2)]
  have hclo : Real.sqrt r ≤ Real.sqrt (2 * r - 1) := by nlinarith
  have hchi : Real.sqrt (2 * r - 1) ≤ 3 / 2 * Real.sqrt r := by nlinarith
  have h1lo : 1 ≤ Real.sqrt (1 + r ^ 2) / r := (le_div_iff₀ hr0).mpr (by simpa using hSlo)
  have h1hi : Real.sqrt (1 + r ^ 2) / r ≤ 5 / 4 := (div_le_iff₀ hr0).mpr hShi
  have h2lo : 1 / 2 ≤ (r - 1) / r := (le_div_iff₀ hr0).mpr (by linarith)
  have h2hi : (r - 1) / r ≤ 1 := (div_le_iff₀ hr0).mpr (by linarith)
  have h3lo : 1 ≤ Real.sqrt (2 * r - 1) / Real.sqrt r :=
    (le_div_iff₀ hs0).mpr (by simpa using hclo)
  have h3hi : Real.sqrt (2 * r - 1) / Real.sqrt r ≤ 3 / 2 :=
    (div_le_iff₀ hs0).mpr hchi
  rw [sqrtSpeed_factorization hr0]
  constructor
  · have h12 := mul_le_mul h1lo h2lo (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ Real.sqrt (1 + r ^ 2) / r)
    have h123 := mul_le_mul h12 h3lo (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg (by linarith : 0 ≤ Real.sqrt (1 + r ^ 2) / r) (by linarith : 0 ≤ (r - 1) / r))
    norm_num at h123
    exact h123
  · have h12 := mul_le_mul h1hi h2hi (by linarith : 0 ≤ (r - 1) / r) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have h123 := mul_le_mul h12 h3hi (div_nonneg hc0 hs0.le) (by norm_num : (0 : ℝ) ≤ 5 / 4 * 1)
    norm_num at h123
    linarith

/-- Differentiating the square-root radius uses the actual radial equation. -/
theorem hasDerivAt_sqrt_radius {r : ℝ → ℝ} {t : ℝ}
    (h : HasDerivAt r (g (r t)) t) (hr : 0 < r t) :
    HasDerivAt (fun s => Real.sqrt (r s)) (sqrtSpeed (r t)) t := by
  simpa [sqrtSpeed, div_eq_mul_inv, mul_comm] using h.sqrt (ne_of_gt hr)

/-- The true point-vortex ODE gives the claimed square-root radius derivative. -/
theorem hasDerivAt_sqrt_actual_radius {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0)
    (hA : Intrinsic.A (z t) (w t) = 1) (hV : ActualSaddle.V (z t) (w t) = 0)
    (hC : 0 < Intrinsic.C (z t) (w t)) :
    HasDerivAt (fun s => Real.sqrt (Intrinsic.R (z s) (w s)))
      (sqrtSpeed (Intrinsic.R (z t) (w t))) t :=
  hasDerivAt_sqrt_radius (hasDerivAt_R hz hw hz0 hw0 hm hp hA hV hC)
    (Intrinsic.R_pos hz0 hw0)

/-- Integrating the proved speed bounds gives linear square-root growth on
any existing interval in R≥2; no existence is granted by the hypotheses. -/
theorem sqrt_radius_growth {r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hode : ∀ t ∈ Set.Icc a b, HasDerivAt r (g (r t)) t)
    (hr : ∀ t ∈ Set.Icc a b, 2 ≤ r t) :
    Real.sqrt (r a) + (b - a) / 2 ≤ Real.sqrt (r b) ∧
      Real.sqrt (r b) ≤ Real.sqrt (r a) + 2 * (b - a) := by
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => Real.sqrt (r s)) (sqrtSpeed (r t)) t := by
    intro t ht
    exact hasDerivAt_sqrt_radius (hode t ht) (by linarith [hr t ht])
  have hc : ContinuousOn (fun s => Real.sqrt (r s)) (Set.Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => Real.sqrt (r s)) (interior (Set.Icc a b)) := by
    intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hlo : ∀ t ∈ interior (Set.Icc a b),
      1 / 2 ≤ deriv (fun s => Real.sqrt (r s)) t := by
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact (sqrtSpeed_bounds (hr t (interior_subset ht))).1
  have hhi : ∀ t ∈ interior (Set.Icc a b),
      deriv (fun s => Real.sqrt (r s)) t ≤ 2 := by
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact (sqrtSpeed_bounds (hr t (interior_subset ht))).2
  have hl := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hdiff hlo
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have hu := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc hdiff hhi
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  constructor <;> linarith

end EulerLean.Vortex.Outgoing
