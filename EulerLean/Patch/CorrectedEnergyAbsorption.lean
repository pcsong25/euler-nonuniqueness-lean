import EulerLean.Patch.CorrectedEnergyStatic
import EulerLean.Patch.VarianceDeficit

/-!
# Actual rigid corrected energy and variance absorption

Source: PDF pp.76--77. The rotation correction has the source's POSITIVE
sign. The literal static energy comparison and the proved logarithmic
deficit bound absorb the variance coefficient as eta tends to zero with
the geometric constants fixed. No concentration or energy evolution law
is assumed. Temporal control of the actual corrected energy is separate.
-/

noncomputable section

namespace EulerLean.Patch.CorrectedEnergyAbsorption

open Set Filter MeasureTheory CorrectedEnergyStatic
open scoped ENNReal Topology

def rigidEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) (Ω : ℝ) : ℝ :=
  correctedEnergy η ε μ P + Ω / 2 * ∑ i, ε i * variance (μ i)

theorem abs_signed_variance_le {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hμpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x) :
    |∑ i, ε i * variance (μ i)| ≤ ∑ i, variance (μ i) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hI : 0 ≤ variance (μ i) := integral_nonneg_of_ae
    ((hμpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have he : |ε i| = 1 := by
    have hs : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  simp only [abs_mul, he, abs_of_nonneg hI, one_mul, le_refl]

/-- The actual positive rotation correction preserves the source static
coercivity, with the rotation magnitude displayed explicitly. -/
theorem rigidEnergy_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) (Ω : ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume)
    (hμpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0)
    {r ell A : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center (μ i)) r → μ i x = 0)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖center (μ i) - center (μ j)‖)
    (hP : ∀ i x, ‖x - center (μ i)‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ i x, ‖x - center (μ i)‖ < 2 * r →
      ‖AdaptedDerivativeBounds.secondDerivative P x‖ ≤ A) :
    |rigidEnergy η ε μ P Ω + (1 / 2 : ℝ) * (∑ i, deficit η (μ i))| ≤
      (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2) * ∑ i, variance (μ i) := by
  have hstatic := (correctedEnergy_bound η ε μ P hε hμ1 hμT hμpos hmass
    hεsum hr hell hrl hs hsep hP hH).2
  have hrot : |Ω / 2 * ∑ i, ε i * variance (μ i)| ≤
      |Ω| / 2 * ∑ i, variance (μ i) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_signed_variance_le ε μ hε hμpos)
      (div_nonneg (abs_nonneg Ω) (by norm_num))
  calc
    _ = |(correctedEnergy η ε μ P + (1 / 2 : ℝ) * (∑ i, deficit η (μ i))) +
        Ω / 2 * ∑ i, ε i * variance (μ i)| := by congr 1; unfold rigidEnergy; ring
    _ ≤ |correctedEnergy η ε μ P + (1 / 2 : ℝ) * (∑ i, deficit η (μ i))| +
        |Ω / 2 * ∑ i, ε i * variance (μ i)| := abs_add_le _ _
    _ ≤ _ := by nlinarith [hstatic, hrot]

/-- Actual bounded compact unit-mass densities with the exact disk height
satisfy the absorbed variance estimate. The only smallness condition is
on the explicit geometric logarithmic coefficient, not on the variance. -/
theorem variance_absorption {ι : Type*} [Fintype ι] [LinearOrder ι]
    {η : ℝ} (hη : 0 < η) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) (Ω : ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume)
    (hμpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0)
    {r ell A : ℝ} (hηr : η < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center (μ i)) r → μ i x = 0)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖center (μ i) - center (μ j)‖)
    (hP : ∀ i x, ‖x - center (μ i)‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ i x, ‖x - center (μ i)‖ < 2 * r →
      ‖AdaptedDerivativeBounds.secondDerivative P x‖ ≤ A)
    (hsmall : 2 * (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2) *
      (4 * r ^ 2 / Real.log (r / η)) ≤ 1 / 2) :
    (∑ i, variance (μ i)) ≤ 4 * (Fintype.card ι : ℝ) * η ^ 2 +
      4 * (4 * r ^ 2 / Real.log (r / η)) * |rigidEnergy η ε μ P Ω| := by
  let I := ∑ i, variance (μ i)
  let D := ∑ i, deficit η (μ i)
  let C := 16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2
  let e := 4 * r ^ 2 / Real.log (r / η)
  let Q := rigidEnergy η ε μ P Ω
  have hI : 0 ≤ I := Finset.sum_nonneg fun i _ => integral_nonneg_of_ae
    ((hμpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have he : 0 ≤ e := div_nonneg (by positivity)
    (Real.log_pos ((one_lt_div hη).mpr hηr)).le
  have hstatic : |Q + (1 / 2 : ℝ) * D| ≤ C * I :=
    rigidEnergy_bound η ε μ P Ω hε hμ1 hμT hμpos hmass hεsum
      (hη.trans hηr) hell hrl hs hsep hP hH
  have hD : D ≤ 2 * C * I + 2 * |Q| := by
    have ht := (le_abs_self (Q + (1 / 2 : ℝ) * D)).trans hstatic
    linarith [neg_abs_le Q]
  have hv : I ≤ (Fintype.card ι : ℝ) * (2 * η ^ 2) + e * D :=
    VarianceDeficit.sum_variance_le_source hη hηr μ hμ1 hμpos hheight hmass hs
  have hmul := mul_le_mul_of_nonneg_left hD he
  have hsmallI := mul_le_mul_of_nonneg_right hsmall hI
  change 2 * C * e * I ≤ (1 / 2 : ℝ) * I at hsmallI
  change I ≤ 4 * (Fintype.card ι : ℝ) * η ^ 2 + 4 * e * |Q|
  nlinarith [hv, hmul, hsmallI]

/-- With the support radius and geometric coefficient fixed first, the
displayed absorption condition holds for every sufficiently small eta. -/
theorem eventually_small_coefficient {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      2 * C * (4 * r ^ 2 / Real.log (r / η)) < (1 / 2 : ℝ) := by
  have ht := (VarianceDeficit.tendsto_source_coefficient_zero hr).const_mul (2 * C)
  simp only [mul_zero] at ht
  exact ht.eventually_lt_const (by norm_num)

end EulerLean.Patch.CorrectedEnergyAbsorption
