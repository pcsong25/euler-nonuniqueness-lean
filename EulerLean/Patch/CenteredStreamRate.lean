import EulerLean.Patch.CenteredDensityEstimate
import EulerLean.Patch.LocalMaterialStreamHessian
import EulerLean.Patch.AdaptedVelocityStream

/-!
# Actual centered exterior-stream rates

Source: equation (7.3), page 76, and the Hessian estimate after (7.4),
page 77. The transporting vector is frozen in space. Actual local scalar
and vector fields supply all derivatives and weighted integrabilities.
The general scalar identity is independent of gauge. A proved local
spatial-derivative bridge transfers the material Hessian from the actual
radial primitive to any genuinely supplied C3 scalar stream. Equality of
scalar gauges or of their material Hessians is never assumed.
No temporal energy law or concentration conclusion is assumed or asserted.
-/

noncomputable section
namespace EulerLean.Patch.CenteredStreamRate

open Set Filter MeasureTheory InnerProductSpace Euler
open AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian
open scoped ENNReal Topology

def center (μ : Plane → ℝ) : Plane := ∫ x : Plane, μ x • x

def timePartial (P : SpaceTime → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  fderiv ℝ P (t, x) (1, 0)

/-- Literal constant and linear subtraction at the actual centroid. -/
def remainder (f : Plane → ℝ) (b x : Plane) : ℝ :=
  f x - f b - fderiv ℝ f b (x - b)

def exteriorError (μ : Plane → ℝ) (V : SpaceTime → Plane) (t : ℝ) : Plane :=
  ∫ x : Plane, μ x • (V (t, x) - V (t, center μ))

def centeredRate (μ : Plane → ℝ) (P : SpaceTime → ℝ) (V : SpaceTime → Plane)
    (t : ℝ) (v : Plane) : ℝ :=
  ((∫ x : Plane, μ x * timePartial P t x) - timePartial P t (center μ)) +
    inner ℝ (perp v) (exteriorError μ V t)

theorem contDiffAt_directional {P : SpaceTime → ℝ} {t : ℝ} {x : Plane}
    (hP : ContDiffAt ℝ 2 P (t, x)) (w : SpaceTime) :
    ContDiffAt ℝ 1 (fun y : Plane => fderiv ℝ P (t, y) w) x :=
  ((hP.fderiv_right (m := 1) (by norm_num)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

/-- The plus sign follows from the actual spatial derivative and the
physical perpendicular orientation, rather than a cross-term hypothesis. -/
theorem materialScalar_eq {P : SpaceTime → ℝ} {V : SpaceTime → Plane} {t : ℝ} {x : Plane}
    (hP : DifferentiableAt ℝ P (t, x))
    (hstream : perp (gradient (fun y : Plane => P (t, y)) x) = V (t, x)) (v : Plane) :
    materialScalar P t v x = timePartial P t x + inner ℝ (perp v) (V (t, x)) := by
  have hspace : Dx P (t, x) v = inner ℝ (perp v) (V (t, x)) := by
    rw [← hstream]
    change fderiv ℝ (fun y : Plane => P (t, y)) x v = _
    rw [← inner_gradient_left]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, perp_re, perp_im]
    ring
  have hsplit : materialScalar P t v x = timePartial P t x + Dx P (t, x) v := by
    rw [Dx_eq_spatialRestrict hP]
    change fderiv ℝ P (t, x) (1, v) =
      fderiv ℝ P (t, x) (1, 0) + fderiv ℝ P (t, x) (0, v)
    rw [← map_add]
    congr 1; simp
  rw [hsplit, hspace]

/-- Genuine local scalar regularity and the actual stream relation imply
local continuity of the vector field, with no continuity oracle for V. -/
theorem continuousOn_velocity {P : SpaceTime → ℝ} {V : SpaceTime → Plane}
    {t r : ℝ} {b : Plane} (hr : 0 < r)
    (hP : ∀ x, ‖x - b‖ < 2 * r → ContDiffAt ℝ 2 P (t, x))
    (hstream : ∀ x, ‖x - b‖ < 2 * r → perp (gradient (fun y => P (t, y)) x) = V (t, x)) :
    ContinuousOn (fun x : Plane => V (t, x)) (Metric.closedBall b r) := by
  intro x hx
  have hx' : ‖x - b‖ < 2 * r := by
    have hn : ‖x - b‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    linarith
  have hslice : ContDiffAt ℝ 2 (fun y : Plane => P (t, y)) x :=
    (hP x hx').comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hg : ContinuousAt (fun y : Plane => gradient (fun z : Plane => P (t, z)) y) x :=
    (toDual ℝ Plane).symm.continuous.continuousAt.comp
      (hslice.continuousAt_fderiv (by norm_num))
  have hperp : Continuous (perp : Plane → Plane) := continuous_const.mul continuous_id
  apply ((hperp.continuousAt.comp hg).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Metric.isOpen_ball.mem_nhds
    (show x ∈ Metric.ball b (2 * r) by simpa only [Metric.mem_ball, dist_eq_norm] using hx')] with y hy
  exact (hstream y (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)).symm

/-- Actual unit mass and the true first moment remove the constant and
linear terms only after every weighted integral is known integrable. -/
theorem integral_remainder_eq {μ f : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hmass : (∫ x : Plane, μ x) = 1) {r : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center μ) r → μ x = 0)
    (hf : ContinuousOn f (Metric.closedBall (center μ) r)) :
    Integrable (fun x : Plane => μ x * remainder f (center μ) x) volume ∧
      (∫ x : Plane, μ x * remainder f (center μ) x) = (∫ x : Plane, μ x * f x) - f (center μ) := by
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using CenteredDensityEstimate.integrable_weighted
      hTop hs (f := fun _ => (1 : ℝ)) continuousOn_const
  have hμf : Integrable (fun x : Plane => μ x * f x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs hf
  have hμv : Integrable (fun x : Plane => μ x • (x - center μ)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs (continuous_id.sub continuous_const).continuousOn
  have hD : Integrable (fun x : Plane => μ x * fderiv ℝ f (center μ) (x - center μ)) volume := by
    simpa only [map_smul, smul_eq_mul] using (fderiv ℝ f (center μ)).integrable_comp hμv
  have hzero : (∫ x : Plane, μ x * fderiv ℝ f (center μ) (x - center μ)) = 0 := by
    have hz := CenteredDensityEstimate.first_moment_centroid hTop hs hmass
    change (∫ x : Plane, μ x • (x - center μ)) = 0 at hz
    have he := (fderiv ℝ f (center μ)).integral_comp_comm hμv
    simp only [map_smul, smul_eq_mul] at he
    rw [hz, map_zero] at he
    exact he
  have heq : (fun x : Plane => μ x * remainder f (center μ) x) = fun x =>
      (μ x * f x - μ x * f (center μ)) - μ x * fderiv ℝ f (center μ) (x - center μ) := by
    funext x
    dsimp only [remainder]
    ring
  have hsub : Integrable (fun x : Plane => μ x * f x - μ x * f (center μ)) volume :=
    hμf.sub (hμ.mul_const _)
  refine ⟨by rw [heq]; exact hsub.sub hD, ?_⟩
  rw [heq, integral_sub hsub hD, integral_sub hμf (hμ.mul_const _),
    integral_mul_const, hmass, one_mul, hzero, sub_zero]

/-- The exact static source rate, including all displayed integrabilities
and its true centered-material remainder representation. -/
theorem centeredRate_eq_remainder {μ : Plane → ℝ} {P : SpaceTime → ℝ} {V : SpaceTime → Plane}
    {t r : ℝ} (hr : 0 < r) (hTop : MemLp μ ⊤ volume) (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center μ) r → μ x = 0)
    (hP : ∀ x, ‖x - center μ‖ < 2 * r → ContDiffAt ℝ 2 P (t, x))
    (hstream : ∀ x, ‖x - center μ‖ < 2 * r →
      perp (gradient (fun y => P (t, y)) x) = V (t, x)) (v : Plane) :
    Integrable (fun x : Plane => μ x * timePartial P t x) volume ∧
      Integrable (fun x : Plane => μ x • (V (t, x) - V (t, center μ))) volume ∧
      Integrable (fun x : Plane => μ x * materialScalar P t v x) volume ∧
      Integrable (fun x : Plane => μ x * remainder (materialScalar P t v) (center μ) x) volume ∧
      centeredRate μ P V t v =
        (∫ x : Plane, μ x * materialScalar P t v x) - materialScalar P t v (center μ) ∧
      centeredRate μ P V t v = ∫ x : Plane, μ x * remainder (materialScalar P t v) (center μ) x := by
  have hn (x : Plane) (hx : x ∈ Metric.closedBall (center μ) r) : ‖x - center μ‖ < 2 * r := by
    have hh : ‖x - center μ‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    linarith
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using CenteredDensityEstimate.integrable_weighted
      hTop hs (f := fun _ => (1 : ℝ)) continuousOn_const
  have hPtc : ContinuousOn (timePartial P t) (Metric.closedBall (center μ) r) :=
    fun x hx => (contDiffAt_directional (hP x (hn x hx)) (1, 0)).continuousAt.continuousWithinAt
  have hMatc : ContinuousOn (materialScalar P t v) (Metric.closedBall (center μ) r) :=
    fun x hx => (contDiffAt_directional (hP x (hn x hx)) (1, v)).continuousAt.continuousWithinAt
  have hVc := continuousOn_velocity hr hP hstream
  have hVdiff : ContinuousOn (fun x : Plane => V (t, x) - V (t, center μ))
      (Metric.closedBall (center μ) r) := hVc.sub continuousOn_const
  have hiPt : Integrable (fun x : Plane => μ x * timePartial P t x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs hPtc
  have hiE := CenteredDensityEstimate.integrable_weighted hTop hs hVdiff
  have hiMat : Integrable (fun x : Plane => μ x * materialScalar P t v x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs hMatc
  have hiInner : Integrable (fun x : Plane => μ x * inner ℝ (perp v) (V (t, x) - V (t, center μ))) volume := by
    simpa only [map_smul, smul_eq_mul, innerSL_apply_apply] using (innerSL ℝ (perp v)).integrable_comp hiE
  have hInner : inner ℝ (perp v) (exteriorError μ V t) =
      ∫ x : Plane, μ x * inner ℝ (perp v) (V (t, x) - V (t, center μ)) := by
    simpa only [exteriorError, map_smul, smul_eq_mul, innerSL_apply_apply] using
      ((innerSL ℝ (perp v)).integral_comp_comm hiE).symm
  have hb : ‖center μ - center μ‖ < 2 * r := by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hr
  have hbase := materialScalar_eq ((hP (center μ) hb).differentiableAt (by norm_num)) (hstream _ hb) v
  have heq : centeredRate μ P V t v =
      (∫ x : Plane, μ x * materialScalar P t v x) - materialScalar P t v (center μ) := by
    rw [centeredRate, hInner, sub_add_eq_add_sub, ← integral_add hiPt hiInner]
    have hfun : (fun x : Plane => μ x * timePartial P t x +
        μ x * inner ℝ (perp v) (V (t, x) - V (t, center μ))) =ᵐ[volume]
        (fun x => μ x * materialScalar P t v x - μ x * inner ℝ (perp v) (V (t, center μ))) := by
      filter_upwards [hs] with x hx
      by_cases hin : x ∈ Metric.closedBall (center μ) r
      · rw [materialScalar_eq ((hP x (hn x hin)).differentiableAt (by norm_num)) (hstream _ (hn x hin)) v,
          inner_sub_right]
        ring
      · simp only [hx hin, zero_mul, add_zero, sub_self]
    rw [integral_congr_ae hfun, integral_sub hiMat (hμ.mul_const _), integral_mul_const, hmass, one_mul, hbase]
    ring
  have hrem := integral_remainder_eq hTop hmass hs hMatc
  exact ⟨hiPt, hiE, hiMat, hrem.1, heq, heq.trans hrem.2.symm⟩

set_option maxHeartbeats 800000 in
/-- The actual source material-Jacobian bound gives the true centered rate
bound with coefficient one. Smoothness/divergence zero are required only on
the supplied open tube, and the primitive is the actual local radial stream
with base fixed at this queried centroid. -/
theorem local_stream_rate_bound {μ : Plane → ℝ} {V : SpaceTime → Plane} {I : Set ℝ}
    (hI : IsOpen I) {r : ℝ} (hr : 0 < r) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center μ) r → μ x = 0)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball (center μ) (2 * r)))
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
  have hxball (x : Plane) (hx : ‖x - center μ‖ < 2 * r) : x ∈ Metric.ball (center μ) (2 * r) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center μ) r → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hP (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      ContDiffAt ℝ 2 (ParametricStreamFunction.stream V (center μ)) (t, x) :=
    (LocalStreamExtension.contDiffAt_stream hI h2r hV ht (hxball x hx)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Plane => V (t, x))
      (Metric.ball (center μ) (2 * r)) :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  have hstream (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      perp (gradient (fun y => ParametricStreamFunction.stream V (center μ) (t, y)) x) = V (t, x) :=
    AdaptedVelocityStream.perp_gradient_stream (V := fun z => V (t, z))
      (b := center μ) (x := x) h2r hslice (hdiv t ht) (hxball x hx)
  have hId := centeredRate_eq_remainder (μ := μ)
    (P := ParametricStreamFunction.stream V (center μ)) (V := V) (t := t)
    hr hTop hmass hs' hP hstream v
  have hMat (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      ContDiffAt ℝ 2 (materialScalar (ParametricStreamFunction.stream V (center μ)) t v) x :=
    (LocalMaterialStreamHessian.contDiffAt_materialScalar hI h2r hV ht v (hxball x hx)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hH (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      ‖AdaptedDerivativeBounds.secondDerivative
        (materialScalar (ParametricStreamFunction.stream V (center μ)) t v) x‖ ≤ B :=
    LocalMaterialStreamHessian.norm_hessian_material_stream_le hI h2r hV hdiv ht v
      (hxball x hx) (hB x hx)
  have hmean := CenteredDensityEstimate.average_centroid_bound (μ := μ)
    (P := materialScalar (ParametricStreamFunction.stream V (center μ)) t v)
    hr hTop hpos hmass hs hMat hH
  refine ⟨hId.2.2.2.1, hId.2.2.2.2.2, ?_⟩
  rw [hId.2.2.2.2.1]
  exact hmean.2.2

/-- A genuine stream relation determines its actual spatial one-form. -/
theorem Dx_eq_formMap {P : SpaceTime → ℝ} {V : SpaceTime → Plane} {p : SpaceTime}
    (hstream : perp (gradient (fun x : Plane => P (p.1, x)) p.2) = V p) :
    Dx P p = LocalStreamFunction.formMap (V p) := by
  have hg : gradient (fun x : Plane => P (p.1, x)) p.2 = -perp (V p) := by
    rw [← hstream, perp_perp, neg_neg]
  ext w
  change fderiv ℝ (fun x : Plane => P (p.1, x)) p.2 w = inner ℝ (-perp (V p)) w
  rw [← inner_gradient_left, hg]

/-- Equality of the true local spatial derivatives transfers the first
material derivative by actual mixed-partial symmetry. No scalar gauge or
material-derivative identity is an assumption. -/
theorem fderiv_materialScalar_eq {P Q : SpaceTime → ℝ} {t : ℝ} {x : Plane}
    (hP : ContDiffAt ℝ 2 P (t, x)) (hQ : ContDiffAt ℝ 2 Q (t, x))
    (heq : Dx P =ᶠ[𝓝 (t, x)] Dx Q) (v : Plane) :
    fderiv ℝ (materialScalar P t v) x = fderiv ℝ (materialScalar Q t v) x := by
  have hm := (hasFDerivAt_Dx hP).fderiv.symm.trans
    (heq.fderiv_eq.trans (hasFDerivAt_Dx hQ).fderiv)
  ext w
  rw [fderiv_materialScalar_apply hP, fderiv_materialScalar_apply hQ]
  exact congrArg (fun L : SpaceTime →L[ℝ] Plane →L[ℝ] ℝ => L (1, v) w) hm

set_option maxHeartbeats 800000 in
/-- A genuinely given scalar stream has the same actual material Hessian
as the local radial primitive. Its C3 regularity and local stream relation
are actual data; no equality of gauges or Hessian bound is assumed. -/
theorem hessian_materialScalar_eq_local_stream {P : SpaceTime → ℝ} {V : SpaceTime → Plane}
    {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hdiv : ∀ s ∈ I, ∀ y ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (spatialJacobian V (s, y)).toLinearMap = 0)
    (hP : ∀ s ∈ I, ∀ y ∈ Metric.ball b r, ContDiffAt ℝ 3 P (s, y))
    (hstream : ∀ s ∈ I, ∀ y ∈ Metric.ball b r,
      perp (gradient (fun z => P (s, z)) y) = V (s, y))
    {t : ℝ} (ht : t ∈ I) (v : Plane) {x : Plane} (hx : x ∈ Metric.ball b r) :
    fderiv ℝ (fderiv ℝ (materialScalar P t v)) x =
      fderiv ℝ (fderiv ℝ (materialScalar (ParametricStreamFunction.stream V b) t v)) x := by
  let Q := ParametricStreamFunction.stream V b
  have hQ (s : ℝ) (hs : s ∈ I) (y : Plane) (hy : y ∈ Metric.ball b r) :
      ContDiffAt ℝ 2 Q (s, y) :=
    (LocalStreamExtension.contDiffAt_stream hI hr hV hs hy).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hQstream (s : ℝ) (hs : s ∈ I) (y : Plane) (hy : y ∈ Metric.ball b r) :
      perp (gradient (fun z => Q (s, z)) y) = V (s, y) := by
    have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Plane => V (s, z)) (Metric.ball b r) :=
      hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨hs, hz⟩)
    exact AdaptedVelocityStream.perp_gradient_stream (V := fun z => V (s, z))
      (b := b) (x := y) hr hslice (hdiv s hs) hy
  have heq (y : Plane) (hy : y ∈ Metric.ball b r) : Dx P =ᶠ[𝓝 (t, y)] Dx Q := by
    filter_upwards [(hI.prod Metric.isOpen_ball).mem_nhds
      (show (t, y) ∈ I ×ˢ Metric.ball b r from ⟨ht, hy⟩)] with p hp
    exact (Dx_eq_formMap (hstream p.1 hp.1 p.2 hp.2)).trans
      (Dx_eq_formMap (hQstream p.1 hp.1 p.2 hp.2)).symm
  have heq' : fderiv ℝ (materialScalar P t v) =ᶠ[𝓝 x] fderiv ℝ (materialScalar Q t v) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact fderiv_materialScalar_eq ((hP t ht y hy).of_le (by norm_num))
      (hQ t ht y hy) (heq y hy) v
  exact heq'.fderiv_eq

set_option maxHeartbeats 800000 in
/-- The source bound for ANY genuinely supplied local scalar stream, with
its actual gauge preserved. The material Hessian is derived from actual V,
not assigned as a premise about P or about the desired centered remainder. -/
theorem local_scalar_rate_bound {μ : Plane → ℝ} {P : SpaceTime → ℝ} {V : SpaceTime → Plane}
    {I : Set ℝ} (hI : IsOpen I) {r : ℝ} (hr : 0 < r) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center μ) r → μ x = 0)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball (center μ) (2 * r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (center μ) (2 * r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s, x)).toLinearMap = 0)
    (hP : ∀ s ∈ I, ∀ x ∈ Metric.ball (center μ) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ s ∈ I, ∀ x ∈ Metric.ball (center μ) (2 * r),
      perp (gradient (fun z => P (s, z)) x) = V (s, x))
    {t : ℝ} (ht : t ∈ I) (v : Plane) {B : ℝ}
    (hB : ∀ x, ‖x - center μ‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B) :
    Integrable (fun x : Plane => μ x * remainder (materialScalar P t v) (center μ) x) volume ∧
      centeredRate μ P V t v = ∫ x : Plane, μ x * remainder (materialScalar P t v) (center μ) x ∧
      |centeredRate μ P V t v| ≤ B * ∫ x : Plane, μ x * ‖x - center μ‖ ^ 2 := by
  have h2r : 0 < 2 * r := by positivity
  have hxball (x : Plane) (hx : ‖x - center μ‖ < 2 * r) : x ∈ Metric.ball (center μ) (2 * r) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center μ) r → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hP2 (x : Plane) (hx : ‖x - center μ‖ < 2 * r) : ContDiffAt ℝ 2 P (t, x) :=
    (hP t ht x (hxball x hx)).of_le (by norm_num)
  have hId := centeredRate_eq_remainder (μ := μ) (P := P) (V := V) (t := t)
    hr hTop hmass hs' hP2 (fun x hx => hstream t ht x (hxball x hx)) v
  have hMat (x : Plane) (hx : ‖x - center μ‖ < 2 * r) : ContDiffAt ℝ 2 (materialScalar P t v) x :=
    (((hP t ht x (hxball x hx)).fderiv_right (m := 2) (by norm_num)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have hH (x : Plane) (hx : ‖x - center μ‖ < 2 * r) :
      ‖AdaptedDerivativeBounds.secondDerivative (materialScalar P t v) x‖ ≤ B := by
    change ‖fderiv ℝ (fderiv ℝ (materialScalar P t v)) x‖ ≤ B
    rw [hessian_materialScalar_eq_local_stream hI h2r hV hdiv hP hstream ht v (hxball x hx)]
    exact LocalMaterialStreamHessian.norm_hessian_material_stream_le hI h2r hV hdiv ht v
      (hxball x hx) (hB x hx)
  have hmean := CenteredDensityEstimate.average_centroid_bound (μ := μ) (P := materialScalar P t v)
    hr hTop hpos hmass hs hMat hH
  exact ⟨hId.2.2.2.1, hId.2.2.2.2.2, hId.2.2.2.2.1 ▸ hmean.2.2⟩

end EulerLean.Patch.CenteredStreamRate
