import EulerLean.Patch.VarianceConcentration
import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Patch.BallRearrangement
import EulerLean.Patch.SupportScale
import EulerLean.Euler.IntervalFlow

/-!
# Genuine source estimates at the zero-length physical interval

The actual original RLF initial identity and exact transport identify the
current density at time zero with the initial AE class. Actual bounded
carrier data prove first and 24th moment integrability; the proved ball
rearrangement theorem supplies the logarithmic-deficit sign. All initial
estimates transfer to the SAME current density. A strict constant margin
turns the initial closed carrier into a true open essential carrier.

The numeric small-radius inequality is an explicit outer-threshold input.
No velocity regularity, bound, Osgood modulus, exterior field, endpoint
derivative, future support or zero-time PDE assertion is assumed.
-/

noncomputable section
namespace EulerLean.Patch.ZeroTimeSourceEstimates

open Set Filter MeasureTheory CorrectedEnergyStatic
open scoped ENNReal Topology

theorem estimates_at_zero {η spre Cinit C R : ℝ}
    (hη : 0 < η) (hpre : 0 ≤ spre) (_hCi : 0 ≤ Cinit) (hC : Cinit < C)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn 0 u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn 0 μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ x)
    (hheight : ∀ᵐ x ∂(volume : Measure Plane), μ₀ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ₀ x) = 1)
    (hinit : variance μ₀ + deficit η μ₀ ≤ Cinit * η ^ 2)
    (hinit24 : (∫ x : Plane, μ₀ x * ‖x - center μ₀‖ ^ 24) ≤ Cinit * (η * (1 + spre)) ^ 8)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center μ₀) (Cinit * SupportScale.polynomialRadius η spre) → μ₀ x = 0)
    (hsmall : C * SupportScale.polynomialRadius η spre < R / 2) :
    0 ≤ variance (μ 0) ∧ 0 ≤ deficit η (μ 0) ∧
      variance (μ 0) + deficit η (μ 0) ≤ C * η ^ 2 ∧
      Integrable (fun x : Plane => μ 0 x * ‖x - center (μ 0)‖ ^ 24) volume ∧
      0 ≤ (∫ x : Plane, μ 0 x * ‖x - center (μ 0)‖ ^ 24) ∧
      (∫ x : Plane, μ 0 x * ‖x - center (μ 0)‖ ^ 24) ≤ C * (η * (1 + spre)) ^ 8 ∧
      (∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.ball (center (μ 0)) (C * SupportScale.polynomialRadius η spre) → μ 0 x = 0) ∧
      SourceEssentialSupport.essentialSupport (μ 0) ⊆
        Metric.ball (center (μ 0)) (C * SupportScale.polynomialRadius η spre) ∧
      C * SupportScale.polynomialRadius η spre < R / 2 ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center (μ 0)) (R / 2) → μ 0 x = 0) := by
  have hzero : μ 0 =ᵐ[volume] μ₀ := by
    filter_upwards [hflow.trajectories, htransport 0 ⟨le_rfl, le_rfl⟩] with x hx ht
    simpa only [hx.2.1] using ht
  have hFirst₀ : Integrable (fun x : Plane => μ₀ x • x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs continuousOn_id
  have hFirst : Integrable (fun x : Plane => μ 0 x • x) volume :=
    hFirst₀.congr (hzero.symm.mono fun x hx => by simp only [hx])
  have hcenter : center (μ 0) = center μ₀ :=
    integral_congr_ae (hzero.mono fun x hx => by simp only [hx])
  have hcurrentPos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ 0 x := by
    filter_upwards [hzero, hpos] with x hx hp
    rwa [hx]
  have hSM : AEStronglyMeasurable (μ 0) volume := h1.aestronglyMeasurable.congr hzero.symm
  have hID := VarianceConcentration.variance_deficit_congr hzero η
  have hI0 : 0 ≤ variance (μ 0) :=
    integral_nonneg_of_ae (hcurrentPos.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hsBall : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center μ₀) (Cinit * SupportScale.polynomialRadius η spre + 1) → μ₀ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hin).trans_lt (lt_add_one _))))
  have hDinitial : 0 ≤ deficit η μ₀ := BallRearrangement.deficit_nonneg hη
    h1 hpos hheight hmass (LogarithmicTaylor.ae_support_origin hsBall)
  have hD0 : 0 ≤ deficit η (μ 0) := by rw [hID.2]; exact hDinitial
  have hIDbound : variance (μ 0) + deficit η (μ 0) ≤ C * η ^ 2 := by
    rw [hID.1, hID.2]
    exact hinit.trans (mul_le_mul_of_nonneg_right hC.le (sq_nonneg η))
  have hi24 : Integrable (fun x : Plane => μ₀ x * ‖x - center μ₀‖ ^ 24) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs
      (((continuous_id.sub continuous_const).norm.pow 24).continuousOn)
  have h24eq : (fun x : Plane => μ 0 x * ‖x - center (μ 0)‖ ^ 24) =ᵐ[volume]
      (fun x => μ₀ x * ‖x - center μ₀‖ ^ 24) :=
    hzero.mono fun x hx => by dsimp only; rw [hx, hcenter]
  have h24bound : (∫ x : Plane, μ 0 x * ‖x - center (μ 0)‖ ^ 24) ≤ C * (η * (1 + spre)) ^ 8 := by
    rw [integral_congr_ae h24eq]
    exact hinit24.trans (mul_le_mul_of_nonneg_right hC.le (by positivity))
  have hsClosed : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center (μ 0)) (Cinit * SupportScale.polynomialRadius η spre) → μ 0 x = 0 := by
    rw [hcenter]
    filter_upwards [hzero, hs] with x hx hsx
    exact fun hn => hx.trans (hsx hn)
  have hpoly : 0 < SupportScale.polynomialRadius η spre := by
    unfold SupportScale.polynomialRadius
    exact mul_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos (by linarith only [hpre]) _)
  have hstrict : Cinit * SupportScale.polynomialRadius η spre < C * SupportScale.polynomialRadius η spre :=
    mul_lt_mul_of_pos_right hC hpoly
  have hEss := SourceEssentialSupport.support_subset_closed hSM Metric.isClosed_closedBall hsClosed
  refine ⟨hI0, hD0, hIDbound, hi24.congr h24eq.symm,
    integral_nonneg_of_ae (hcurrentPos.mono fun x hx => mul_nonneg hx (by positivity)), h24bound,
    ?_, ?_, hsmall, ?_⟩
  · filter_upwards [hsClosed] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hstrict)))
  · intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hEss hx)).trans_lt hstrict)
  · filter_upwards [hsClosed] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall (hstrict.le.trans hsmall.le) hin))

end EulerLean.Patch.ZeroTimeSourceEstimates
