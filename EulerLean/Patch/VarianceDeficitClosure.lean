import EulerLean.Patch.RotationCost

/-!
# Scalar closure of variance, deficit and corrected-energy estimates

Source: the absorption and integrable-cost Gronwall argument after (7.4),
PDF page 77. This is a generic scalar analytic implication from genuine
AC/derivative data, a nonnegative integrable cost, the displayed static
energy comparison and the variance-deficit estimate. All quantitative
bounds are conclusions. The actual density/PDE lemmas must separately
discharge these hypotheses; this is not the full concentration lemma.
-/

noncomputable section
namespace EulerLean.Patch.VarianceDeficitClosure

open Set Filter MeasureTheory
open scoped Topology

/-- The actual static comparison controls the deficit by variance and
the absolute corrected energy, with the source factor two. -/
theorem deficit_le_of_energy_comparison {I D Q C : ℝ}
    (hstatic : |Q + D / 2| ≤ C * I) : D ≤ 2 * C * I + 2 * |Q| := by
  have ht := (le_abs_self (Q + D / 2)).trans hstatic
  linarith [neg_abs_le Q]

/-- The small geometric coefficient is absorbed without assuming any
variance or energy bound. The constant and energy terms retain eta². -/
theorem variance_absorption_at {I D Q a η e C : ℝ}
    (hI0 : 0 ≤ I) (he0 : 0 ≤ e) (hsmall : 2 * C * e ≤ 1 / 2)
    (hvariance : I ≤ a * η ^ 2 + e * D) (hstatic : |Q + D / 2| ≤ C * I) :
    I ≤ 2 * a * η ^ 2 + 4 * e * |Q| := by
  have hD := deficit_le_of_energy_comparison hstatic
  have hmul := mul_le_mul_of_nonneg_left hD he0
  have hsmallI := mul_le_mul_of_nonneg_right hsmall hI0
  nlinarith

/-- Uniform quadratic control of the actual energy, variance and deficit
from their stated scalar inequalities. The constant M is fixed before all
physical times and contains only the integrated cost budget, never S. -/
theorem closure {I D Q q k : ℝ → ℝ} {S a C G K Cinit η e : ℝ}
    (hS : 0 ≤ S) (hQ : AbsolutelyContinuousOnInterval Q 0 S)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt Q (q t) t)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hk0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ k t)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hG : 0 ≤ G) (hK0 : 0 ≤ K) (hCinit : 0 ≤ Cinit)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hsmall : 2 * C * e ≤ 1 / 2)
    (hI0 : ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ I t)
    (hD0 : ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ D t)
    (hvariance : ∀ t ∈ Icc (0 : ℝ) S, I t ≤ a * η ^ 2 + e * D t)
    (hstatic : ∀ t ∈ Icc (0 : ℝ) S, |Q t + D t / 2| ≤ C * I t)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), |q t| ≤ G * k t * I t)
    (hQ0 : |Q 0| ≤ Cinit * η ^ 2) (hK : (∫ s in 0..S, k s) ≤ K) :
    let M := (Cinit + 2 * a * G * K) * Real.exp (4 * G * K)
    Integrable q ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ t ∈ Icc (0 : ℝ) S,
        |Q t| ≤ M * η ^ 2 ∧
        I t ≤ (2 * a + 4 * M) * η ^ 2 ∧
        D t ≤ (2 * C * (2 * a + 4 * M) + 2 * M) * η ^ 2 ∧
        0 ≤ I t + D t + |Q t| ∧
        I t + D t + |Q t| ≤ ((1 + 2 * C) * (2 * a + 4 * M) + 3 * M) * η ^ 2 := by
  let M := (Cinit + 2 * a * G * K) * Real.exp (4 * G * K)
  have hM0 : 0 ≤ M := mul_nonneg
    (add_nonneg hCinit (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hG) hK0))
    (Real.exp_pos _).le
  have habs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : I t ≤ 2 * a * η ^ 2 + 4 * e * |Q t| :=
    variance_absorption_at (hI0 t ht) he0 hsmall (hvariance t ht) (hstatic t ht)
  have hb : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      |q t| ≤ k t * ((2 * a * G) * η ^ 2 + (4 * G) * e * |Q t|) := by
    filter_upwards [hbound,
      hk0.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t ht hkpos htmem
    calc
      |q t| ≤ G * k t * I t := ht
      _ ≤ G * k t * (2 * a * η ^ 2 + 4 * e * |Q t|) :=
        mul_le_mul_of_nonneg_left (habs t (Ioo_subset_Icc_self htmem)) (mul_nonneg hG hkpos)
      _ = _ := by ring
  obtain ⟨hqi, henergy⟩ := RotationCost.quadratic_bound_of_integrated_cost hS hQ hq hk hk0 hCinit
    (mul_nonneg (mul_nonneg (by norm_num) ha) hG) (mul_nonneg (by norm_num) hG) he0 he1 hQ0 hK hb
  refine ⟨hqi, fun t ht => ?_⟩
  have hQt : |Q t| ≤ M * η ^ 2 := henergy t ht
  have heQt : e * |Q t| ≤ M * η ^ 2 :=
    (mul_le_of_le_one_left (abs_nonneg (Q t)) he1).trans hQt
  have hIt : I t ≤ (2 * a + 4 * M) * η ^ 2 := by
    have htI := habs t ht
    nlinarith
  have hDt : D t ≤ (2 * C * (2 * a + 4 * M) + 2 * M) * η ^ 2 := by
    have htD := deficit_le_of_energy_comparison (hstatic t ht)
    have hi := mul_le_mul_of_nonneg_left hIt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
    have hq' := mul_le_mul_of_nonneg_left hQt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  refine ⟨hQt, hIt, hDt, add_nonneg (add_nonneg (hI0 t ht) (hD0 t ht)) (abs_nonneg _), ?_⟩
  have htI := add_le_add (add_le_add hIt hDt) hQt
  nlinarith

end EulerLean.Patch.VarianceDeficitClosure
