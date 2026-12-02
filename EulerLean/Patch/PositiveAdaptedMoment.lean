import EulerLean.Patch.HighMomentInterpolation

/-!
# Genuine positivity of the actual adapted moment

Source: the smooth-even-power route to the compact radius maximum on
PDF page 80. A nonnegative unit-mass density cannot be supported on the
null singleton {0}. The literal adapted power is positive away from zero.
Actual bounded compact support and continuity of the correction establish
the weighted integral before its strict positivity is proved.
-/

noncomputable section
namespace EulerLean.Patch.PositiveAdaptedMoment

open Set Filter MeasureTheory AdaptedRadius HighMomentInterpolation
open scoped ENNReal Topology

theorem adaptedPower_nonneg (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (k : ℕ) (y : Plane) :
    0 ≤ adaptedPower P b θ ε Ω k y := by
  unfold adaptedPower
  positivity

theorem adaptedPower_pos_of_ne_zero (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (k : ℕ)
    {y : Plane} (hy : y ≠ 0) : 0 < adaptedPower P b θ ε Ω k y := by
  unfold adaptedPower
  exact mul_pos (pow_pos (sq_pos_of_pos (norm_pos_iff.mpr hy)) _) (Real.exp_pos _)

/-- Zero adapted integral would force the ACTUAL density to vanish
outside a null singleton, contradicting its genuine unit mass. -/
theorem adapted_integral_pos {μ P : Plane → ℝ} {b : Plane} {θ ε Ω : ℝ} (k : ℕ)
    (h1 : MemLp μ 1 volume) (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y)
    (hmass : (∫ y : Plane, μ y) = 1)
    (hi : Integrable (fun y : Plane => μ y * adaptedPower P b θ ε Ω k y) volume) :
    0 < ∫ y : Plane, μ y * adaptedPower P b θ ε Ω k y := by
  have hnn : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y * adaptedPower P b θ ε Ω k y :=
    hpos.mono fun y hy => mul_nonneg hy (adaptedPower_nonneg P b θ ε Ω k y)
  have hnonneg := integral_nonneg_of_ae hnn
  apply lt_of_le_of_ne hnonneg
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp heq.symm
  have hμzero : μ =ᵐ[volume] 0 := by
    filter_upwards [hz, (volume : Measure Plane).ae_ne 0] with y hy hy0
    exact (mul_eq_zero.mp hy).resolve_right (ne_of_gt (adaptedPower_pos_of_ne_zero P b θ ε Ω k hy0))
  have hmass0 := (integral_eq_zero_iff_of_nonneg_ae hpos (memLp_one_iff_integrable.mp h1)).mpr hμzero
  rw [hmass] at hmass0
  norm_num at hmass0

/-- The genuine source nu24 integral is both integrable and strictly
positive under actual compact density and correction regularity inputs. -/
theorem adaptedMoment_pos {μ P : Plane → ℝ} {b : Plane} {θ ε Ω R : ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y) (hmass : (∫ y : Plane, μ y) = 1)
    (hs : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → μ y = 0)
    (hq : ContinuousOn (correction P b θ ε Ω) (Metric.closedBall (0 : Plane) R)) :
    Integrable (fun y : Plane => μ y * adaptedPower P b θ ε Ω 12 y) volume ∧
      0 < adaptedMoment μ P b θ ε Ω := by
  have hc : ContinuousOn (adaptedPower P b θ ε Ω 12) (Metric.closedBall (0 : Plane) R) :=
    ((continuous_norm.pow 2).pow 12).continuousOn.mul
      ((hq.const_mul (((2 * 12 : ℕ) : ℝ))).rexp)
  have hi := CenteredDensityEstimate.integrable_weighted hTop hs hc
  exact ⟨hi, adapted_integral_pos 12 h1 hpos hmass hi⟩

end EulerLean.Patch.PositiveAdaptedMoment
