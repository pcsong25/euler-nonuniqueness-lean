import EulerLean.Patch.CenteredStreamRate
import EulerLean.Patch.MaterialStreamHessianC1

/-!
# Actual radial centered-stream rates with first-order time regularity

Source: (7.3)--(7.4), PDF pp.76--77. Genuine joint C1 of a scalar stream
is enough for its original full first derivative to be continuous and
for every weighted row in the centered material-remainder identity to
be integrable. Actual mass and first moment cancel the constant/linear
terms only AFTER those integrability certificates have been derived.

The selected-time bound is for the ACTUAL fixed-base radial primitive.
Joint C1 of V and its actual spatial Jacobian, smooth spatial slices and
divergence zero derive that primitive's joint C1, its material scalar's
spatial C2, and the actual Hessian norm identity. The unchanged quadratic
Taylor estimate gives coefficient ONE times B*variance. The vector v is
frozen in space. No pure second-time jet, joint time infinity, scalar
material-Hessian certificate or claim about raw time jets of a merely
C0-time prescribed stream is made. Temporal energy laws are separate.
-/

noncomputable section
namespace EulerLean.Patch.CenteredStreamRateC1

open Set Filter MeasureTheory InnerProductSpace Euler
open AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian CenteredStreamRate
open scoped ENNReal Topology

/-- Actual joint C1 gives all original tested integrabilities before
mass/centroid cancellation identifies the literal centered remainder. -/
theorem centeredRate_eq_remainder {μ : Plane → ℝ} {P : SpaceTime → ℝ}
    {V : SpaceTime → Plane} {I : Set ℝ} (hI : IsOpen I) {r : ℝ} (hr : 0 < r)
    (hTop : MemLp μ ⊤ volume) (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center μ) r → μ x = 0)
    (hP : ContDiffOn ℝ 1 P (I ×ˢ Metric.ball (center μ) (2 * r)))
    (hV : ContinuousOn V (I ×ˢ Metric.ball (center μ) (2 * r)))
    (hstream : ∀ s ∈ I, ∀ x ∈ Metric.ball (center μ) (2 * r),
      perp (gradient (fun y => P (s, y)) x) = V (s, x))
    {t : ℝ} (ht : t ∈ I) (v : Plane) :
    Integrable (fun x : Plane => μ x * timePartial P t x) volume ∧
      Integrable (fun x : Plane => μ x • (V (t, x) - V (t, center μ))) volume ∧
      Integrable (fun x : Plane => μ x * materialScalar P t v x) volume ∧
      Integrable (fun x : Plane => μ x * remainder (materialScalar P t v) (center μ) x) volume ∧
      centeredRate μ P V t v =
        (∫ x : Plane, μ x * materialScalar P t v x) - materialScalar P t v (center μ) ∧
      centeredRate μ P V t v = ∫ x : Plane, μ x * remainder (materialScalar P t v) (center μ) x := by
  have hn (x : Plane) (hx : x ∈ Metric.closedBall (center μ) r) :
      x ∈ Metric.ball (center μ) (2 * r) := by
    have hh : ‖x - center μ‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
  have hD : ContinuousOn (fun x : Plane => fderiv ℝ P (t, x)) (Metric.closedBall (center μ) r) :=
    (hP.continuousOn_fderiv_of_isOpen (hI.prod Metric.isOpen_ball) (by norm_num)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hn x hx⟩)
  have hPtc : ContinuousOn (timePartial P t) (Metric.closedBall (center μ) r) :=
    hD.clm_apply continuousOn_const
  have hMatc : ContinuousOn (materialScalar P t v) (Metric.closedBall (center μ) r) :=
    hD.clm_apply continuousOn_const
  have hVc : ContinuousOn (fun x : Plane => V (t, x)) (Metric.closedBall (center μ) r) :=
    hV.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hn x hx⟩)
  have hPD (x : Plane) (hx : x ∈ Metric.ball (center μ) (2 * r)) :
      DifferentiableAt ℝ P (t, x) :=
    (hP.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using CenteredDensityEstimate.integrable_weighted
      hTop hs (f := fun _ => (1 : ℝ)) continuousOn_const
  have hiPt : Integrable (fun x : Plane => μ x * timePartial P t x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs hPtc
  have hiE : Integrable (fun x : Plane => μ x • (V (t, x) - V (t, center μ))) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs (hVc.sub continuousOn_const)
  have hiMat : Integrable (fun x : Plane => μ x * materialScalar P t v x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs hMatc
  have hiInner : Integrable (fun x : Plane => μ x * inner ℝ (perp v) (V (t, x) - V (t, center μ))) volume := by
    simpa only [map_smul, smul_eq_mul, innerSL_apply_apply] using (innerSL ℝ (perp v)).integrable_comp hiE
  have hInner : inner ℝ (perp v) (exteriorError μ V t) =
      ∫ x : Plane, μ x * inner ℝ (perp v) (V (t, x) - V (t, center μ)) := by
    simpa only [exteriorError, map_smul, smul_eq_mul, innerSL_apply_apply] using
      ((innerSL ℝ (perp v)).integral_comp_comm hiE).symm
  have hb : center μ ∈ Metric.ball (center μ) (2 * r) := Metric.mem_ball_self (by positivity)
  have hbase := materialScalar_eq (hPD (center μ) hb) (hstream t ht _ hb) v
  have heq : centeredRate μ P V t v =
      (∫ x : Plane, μ x * materialScalar P t v x) - materialScalar P t v (center μ) := by
    rw [centeredRate, hInner, sub_add_eq_add_sub, ← integral_add hiPt hiInner]
    have hfun : (fun x : Plane => μ x * timePartial P t x +
        μ x * inner ℝ (perp v) (V (t, x) - V (t, center μ))) =ᵐ[volume]
        (fun x => μ x * materialScalar P t v x - μ x * inner ℝ (perp v) (V (t, center μ))) := by
      filter_upwards [hs] with x hx
      by_cases hin : x ∈ Metric.closedBall (center μ) r
      · rw [materialScalar_eq (hPD x (hn x hin)) (hstream t ht x (hn x hin)) v,
          inner_sub_right]
        ring
      · simp only [hx hin, zero_mul, add_zero, sub_self]
    rw [integral_congr_ae hfun, integral_sub hiMat (hμ.mul_const _), integral_mul_const,
      hmass, one_mul, hbase]
    ring
  have hrem := integral_remainder_eq hTop hmass hs hMatc
  exact ⟨hiPt, hiE, hiMat, hrem.1, heq, heq.trans hrem.2.symm⟩

/-- The ACTUAL radial stream has a genuine centered material remainder
and the source B*variance bound with coefficient one. -/
theorem local_stream_rate_bound {μ : Plane → ℝ} {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {r : ℝ} (hr : 0 < r) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center μ) r → μ x = 0)
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball (center μ) (2 * r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball (center μ) (2 * r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s, x))
      (Metric.ball (center μ) (2 * r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (center μ) (2 * r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s, x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (v : Plane) {B : ℝ}
    (hB : ∀ x, ‖x - center μ‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B) :
    Integrable (fun x : Plane => μ x * remainder
      (materialScalar (ParametricStreamFunction.stream V (center μ)) t v) (center μ) x) volume ∧
      centeredRate μ (ParametricStreamFunction.stream V (center μ)) V t v =
        (∫ x : Plane, μ x * remainder
          (materialScalar (ParametricStreamFunction.stream V (center μ)) t v) (center μ) x) ∧
      |centeredRate μ (ParametricStreamFunction.stream V (center μ)) V t v| ≤
        B * ∫ x : Plane, μ x * ‖x - center μ‖ ^ 2 := by
  have h2r : 0 < 2 * r := by positivity
  have hxball (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      x ∈ Metric.ball (center μ) (2 * r) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center μ) r → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hQ := CenteredLocalStreamC1.contDiffOn_stream hI h2r hV
  have hStream (s : ℝ) (hs : s ∈ I) (x : Plane) (hx : x ∈ Metric.ball (center μ) (2 * r)) :
      perp (gradient (fun y => ParametricStreamFunction.stream V (center μ) (s, y)) x) = V (s, x) :=
    AdaptedVelocityStream.perp_gradient_stream (V := fun z => V (s, z))
      (b := center μ) (x := x) h2r (hSlice s hs) (hdiv s hs) hx
  have hId := centeredRate_eq_remainder hI hr hTop hmass hs' hQ hV.continuousOn hStream ht v
  have hM := MaterialStreamHessianC1.contDiffOn_material_radial_scalar hI h2r hV hG hSlice hdiv ht v
  have hMat (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      ContDiffAt ℝ 2 (materialScalar (ParametricStreamFunction.stream V (center μ)) t v) x :=
    hM.contDiffAt (Metric.isOpen_ball.mem_nhds (hxball x hx))
  have hH (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      ‖AdaptedDerivativeBounds.secondDerivative
        (materialScalar (ParametricStreamFunction.stream V (center μ)) t v) x‖ ≤ B := by
    change ‖fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V (center μ)) t v)) x‖ ≤ B
    rw [MaterialStreamHessianC1.norm_hessian_radial_stream hI h2r hV hG hSlice hdiv
      (show (t, x) ∈ I ×ˢ Metric.ball (center μ) (2 * r) from ⟨ht, hxball x hx⟩) v]
    exact hB x hx
  have hmean := CenteredDensityEstimate.average_centroid_bound
    hr hTop hpos hmass hs hMat hH
  exact ⟨hId.2.2.2.1, hId.2.2.2.2.2, hId.2.2.2.2.1 ▸ hmean.2.2⟩

end EulerLean.Patch.CenteredStreamRateC1
