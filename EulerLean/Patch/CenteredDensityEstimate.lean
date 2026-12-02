import EulerLean.Patch.CenteredStreamBounds
import EulerLean.Patch.EnergyBoundary

/-!
# Actual centered density averages and quadratic remainders

Source: the quadratic Taylor errors following (7.2), page 76.
The density has actual unit mass and zero first moment about its center.
Local C2 regularity and the genuine Hessian bound supply the quadratic
error; all weighted integrals are established before centering is used.
-/

noncomputable section

namespace EulerLean.Patch.CenteredDensityEstimate

open Set Filter MeasureTheory AdaptedRadius AdaptedDerivativeBounds
open scoped ENNReal

theorem integrable_weighted {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume) {b : Plane} {r : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b r → μ x = 0)
    {f : Plane → F} (hf : ContinuousOn f (Metric.closedBall b r)) :
    Integrable (fun x => μ x • f x) volume := by
  have hi : IntegrableOn (fun x => μ x • f x) (Metric.closedBall b r) volume :=
    (hf.integrableOn_compact (isCompact_closedBall b r)).smul_of_top_right (hTop.restrict _)
  apply hi.integrable_of_ae_notMem_eq_zero
  filter_upwards [hs] with x hx
  exact fun hn => by rw [hx hn, zero_smul]

theorem first_moment_centroid {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    {d : Plane} {r : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d r → μ x = 0)
    (hmass : (∫ x : Plane, μ x) = 1) :
    (∫ x : Plane, μ x • (x - (∫ z : Plane, μ z • z))) = 0 := by
  let b : Plane := ∫ z : Plane, μ z • z
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using
      (integrable_weighted hTop hs (f := fun _ => (1 : ℝ)) continuousOn_const)
  have hi : Integrable (fun x => μ x • x) volume :=
    integrable_weighted hTop hs continuousOn_id
  have hc : Integrable (fun x => μ x • b) volume := hμ.smul_const b
  have heq : (fun x => μ x • (x - b)) = fun x => μ x • x - μ x • b := by
    funext x
    exact smul_sub _ _ _
  change (∫ x : Plane, μ x • (x - b)) = 0
  rw [heq, integral_sub hi hc, integral_smul_const, hmass, one_smul]
  exact sub_self b

theorem average_remainder_bound {μ P : Plane → ℝ} {b : Plane} {r B : ℝ}
    (hr : 0 < r) (hTop : MemLp μ ⊤ volume)
    (hnonneg : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball b r → μ x = 0)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hcenter : (∫ x : Plane, μ x • (x - b)) = 0)
    (hP : ∀ x : Plane, ‖x - b‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖secondDerivative P x‖ ≤ B) :
    Integrable (fun x => μ x * P x) volume ∧
      Integrable (fun x => μ x * ‖x - b‖ ^ 2) volume ∧
      |(∫ x : Plane, μ x * P x) - P b| ≤ B * ∫ x : Plane, μ x * ‖x - b‖ ^ 2 := by
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b r → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hPc : ContinuousOn P (Metric.closedBall b r) := by
    intro x hx
    exact (hP x (by have := (Metric.mem_closedBall.mp hx); rw [dist_eq_norm] at this; linarith)).continuousAt.continuousWithinAt
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using
      (integrable_weighted hTop hs' (f := fun _ => (1 : ℝ)) continuousOn_const)
  have hμP : Integrable (fun x => μ x * P x) volume :=
    integrable_weighted hTop hs' hPc
  have hμv : Integrable (fun x => μ x • (x - b)) volume :=
    integrable_weighted hTop hs' (continuous_id.sub continuous_const).continuousOn
  have hμq : Integrable (fun x => μ x * ‖x - b‖ ^ 2) volume :=
    integrable_weighted hTop hs' (((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
  have hμD : Integrable (fun x => μ x * fderiv ℝ P b (x - b)) volume := by
    simpa only [map_smul, smul_eq_mul] using (fderiv ℝ P b).integrable_comp hμv
  have hDzero : (∫ x : Plane, μ x * fderiv ℝ P b (x - b)) = 0 := by
    calc
      _ = fderiv ℝ P b (∫ x : Plane, μ x • (x - b)) := by
        simpa only [map_smul, smul_eq_mul] using (fderiv ℝ P b).integral_comp_comm hμv
      _ = 0 := by rw [hcenter, map_zero]
  have hrem : Integrable (fun x => μ x * centeredStream P b (x - b)) volume := by
    convert! (hμP.sub (hμ.mul_const (P b))).sub hμD using 1
    funext x
    simp only [centeredStream, add_sub_cancel, Pi.sub_apply]
    ring
  have hrem_eq : (∫ x : Plane, μ x * centeredStream P b (x - b)) =
      (∫ x : Plane, μ x * P x) - P b := by
    have heq : (fun x => μ x * centeredStream P b (x - b)) =
        fun x => (μ x * P x - μ x * P b) - μ x * fderiv ℝ P b (x - b) := by
      funext x
      simp only [centeredStream, add_sub_cancel]
      ring
    have hsub : Integrable (fun x => μ x * P x - μ x * P b) volume := hμP.sub (hμ.mul_const _)
    rw [heq, integral_sub hsub hμD,
      integral_sub hμP (hμ.mul_const _), integral_mul_const, hmass, one_mul, hDzero, sub_zero]
  refine ⟨hμP, hμq, ?_⟩
  rw [← hrem_eq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x : Plane, B * (μ x * ‖x - b‖ ^ 2) := by
      apply norm_integral_le_of_norm_le (hμq.const_mul B)
      filter_upwards [hnonneg, hs] with x hx hsx
      by_cases hxr : x ∈ Metric.ball b r
      · have hxnorm : ‖x - b‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hxr
        rw [norm_mul, Real.norm_of_nonneg hx, Real.norm_eq_abs]
        have hb := (CenteredStreamBounds.centeredStream_bounds hr hP hH (x - b) hxnorm).1
        exact (mul_le_mul_of_nonneg_left hb hx).trans_eq (by ring)
      · simp only [hsx hxr, zero_mul, norm_zero, mul_zero, le_refl]
    _ = B * ∫ x : Plane, μ x * ‖x - b‖ ^ 2 := integral_const_mul _ _

/-- The center is the actual unit-mass centroid. Its first-moment
cancellation is derived, rather than supplied as a remainder premise. -/
theorem average_centroid_bound {μ P : Plane → ℝ} {r B : ℝ}
    (hr : 0 < r) (hTop : MemLp μ ⊤ volume)
    (hnonneg : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ z • z) r → μ x = 0)
    (hP : ∀ x : Plane, ‖x - (∫ z : Plane, μ z • z)‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ x : Plane, ‖x - (∫ z : Plane, μ z • z)‖ < 2 * r → ‖secondDerivative P x‖ ≤ B) :
    Integrable (fun x => μ x * P x) volume ∧
      Integrable (fun x => μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2) volume ∧
      |(∫ x : Plane, μ x * P x) - P (∫ z : Plane, μ z • z)| ≤
        B * ∫ x : Plane, μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2 := by
  have hs' : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ z : Plane, μ z • z) r → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  exact average_remainder_bound hr hTop hnonneg hs hmass
    (first_moment_centroid hTop hs' hmass) hP hH

end EulerLean.Patch.CenteredDensityEstimate
