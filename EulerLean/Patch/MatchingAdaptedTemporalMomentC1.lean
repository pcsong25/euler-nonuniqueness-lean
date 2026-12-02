import EulerLean.Patch.MatchingAdaptedTimeCostC1
import EulerLean.Patch.AdaptedTemporalMoment

/-!
# The temporal adapted moment from actual first-order time data

Source PDF pp.78--79, the temporal contribution preceding (7.7). The
literal adapted power is spatially continuous from the original prescribed
stream's spatial differentiability. The NEW temporal rate is the original
finite interaction rate plus the fixed queried-base RADIAL material rate;
its spatial continuity is derived from the actual velocity/Jacobian C1
and spatial smoothness. No time derivative of the prescribed scalar is
used, even when it has a merely continuous pure-time gauge.

The SAME original centered rotating density is genuinely integrable with
both tests BEFORE the estimate. The unchanged selected-time source cost
retains E*H, full frozen-index/receiving-index B quantifiers, circulation,
rotation and the exact 24th power. No moment law or global budget is assumed.
-/

noncomputable section
namespace EulerLean.Patch.MatchingAdaptedTemporalMomentC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedInteractionTimeBounds AdaptedTotalTimeBounds HighMomentInterpolation
open ActualAdaptedTimeCost hiding timeRate time_bound_at
open MatchingAdaptedTimeCostC1
open scoped ENNReal Topology

private theorem continuousAt_radial_correctionRate {I : Set ℝ} (hI : IsOpen I)
    {b : Plane} {r : ℝ} (hr : 0 < r) {V : SpaceTime → Plane}
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian V) (I ×ˢ Metric.ball b (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (s,x)) (Metric.ball b (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball b (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian V (s,x)).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ I) (θ ε Ω' ω : ℝ) (b' : Plane) {y : Plane} (hy : ‖y‖ < r) :
    ContinuousAt (correctionRate (ParametricStreamFunction.stream V b) b θ ε Ω' ω t b') y := by
  let P := ParametricStreamFunction.stream V b
  let Q := rotation (Circle.exp θ)
  have hx : b+Q y ∈ Metric.ball b (2*r) := by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    linarith
  have hSp := (LocalStreamSpatialContinuity.spatial_properties (by positivity : 0<2*r) hSlice hdiv).1 t ht
  have hslice : ContDiffAt ℝ 2 (fun x : Plane => P (t,x)) (b+Q y) :=
    (hSp.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hM := (MaterialStreamHessianC1.contDiffOn_material_radial_scalar hI
    (by positivity : 0<2*r) hV hG hSlice hdiv ht b').contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)
  have hMc := (contDiffAt_centeredStream hM).continuousAt.comp Q.continuous.continuousAt
  have hDc := ((contDiffAt_centeredStream hslice).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hperp : ContinuousAt (fun z : Plane => perp (Q z)) y :=
    continuousAt_const.mul Q.continuous.continuousAt
  have hangular := (hDc.comp Q.continuous.continuousAt).clm_apply hperp
  exact ((hMc.add (continuousAt_const.mul hangular)).sub
    (continuousAt_const.mul (continuousAt_id.norm.pow 2))).div_const ε

theorem continuousAt_timeRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (P : SpaceTime → ℝ)
    (c a : ℝ → Plane) (θ Ω : ℝ → ℝ) (t : ℝ) (i : ι) {ell r : ℝ}
    (hell : 0 < ell) (hrl : r ≤ ell / 2)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {I : Set ℝ} (hI : IsOpen I) (ht : t ∈ I)
    (hV : ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (I ×ˢ Metric.ball (centers μ i t) (2*r)))
    (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      (I ×ˢ Metric.ball (centers μ i t) (2*r)))
    (hSlice : ∀ s ∈ I, ContDiffOn ℝ (⊤ : ℕ∞)
      (ClusterVarianceDynamics.exteriorField ε μ u s) (Metric.ball (centers μ i t) (2*r)))
    (hdiv : ∀ s ∈ I, ∀ x ∈ Metric.ball (centers μ i t) (2*r),
      LinearMap.trace ℝ Plane (spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (s,x)).toLinearMap = 0)
    {y : Plane} (hy : ‖y‖ < r) : ContinuousAt (timeRate ε μ u P c a θ Ω i t) y := by
  have hp : ContinuousAt (clusterRate ε (centers μ) θ i t
      (relativeVelocity ε μ P c a Ω t) (centroidDefect ε μ u P t)) y := by
    apply tendsto_finsetSum
    intro j hj
    have ha : ell ≤ ‖rotatedGap θ (centers μ i) (centers μ j) t‖ := by
      simpa only [rotatedGap, LinearIsometryEquiv.norm_map] using hsep j (Finset.mem_erase.mp hj).1
    have hay := separated_add_lower hell ha (hy.le.trans hrl)
    exact continuousAt_const.mul (AdaptedTemporalMoment.continuousAt_interactionRate
      (norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < ell / 2) hay)) _)
  exact hp.add (continuousAt_radial_correctionRate hI
    ((norm_nonneg y).trans_lt hy) hV hG hSlice hdiv ht _ _ _ _ _ hy)

theorem continuousAt_actualPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : SpaceTime → ℝ)
    (θ Ω : ℝ → ℝ) (t : ℝ) (i : ι) {ell r : ℝ}
    (hell : 0 < ell) (hrl : r ≤ ell / 2)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hP : DifferentiableOn ℝ (fun x => P (t,x)) (Metric.ball (centers μ i t) (2*r)))
    {y : Plane} (hy : ‖y‖ < r) :
    ContinuousAt (adaptedPower (regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x)))
      (centers μ i t) (θ t) (ε i) (Ω t) 12) y := by
  let x := centers μ i t + rotation (Circle.exp (θ t)) y
  have hx : ‖x - centers μ i t‖ < 2 * r := by
    dsimp only [x]
    simp only [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    have hr := (norm_nonneg y).trans_lt hy
    linarith
  have hp : ContDiffAt ℝ 0 (regularPointStream ε (fun j => centers μ j t) i (fun z => P (t, z))) x := by
    apply ContDiffAt.add _ ((contDiffOn_zero.mpr hP.continuousOn).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)))
    apply ContDiffAt.sum
    intro j hj
    have hn : x - centers μ j t ≠ 0 := by
      have ha : ell ≤ ‖centers μ i t - centers μ j t‖ := hsep j (Finset.mem_erase.mp hj).1
      have hay := separated_add_lower hell ha (show ‖rotation (Circle.exp (θ t)) y‖ ≤ ell / 2 by
        rw [LinearIsometryEquiv.norm_map]; exact hy.le.trans hrl)
      apply norm_pos_iff.mp
      have heq : x - centers μ j t = (centers μ i t - centers μ j t) + rotation (Circle.exp (θ t)) y := by
        dsimp only [x]; abel
      rw [heq]
      exact lt_of_lt_of_le (by linarith : 0 < ell / 2) hay
    exact contDiffAt_const.mul (((contDiffAt_G0 hn).of_le
      (WithTop.coe_le_coe.mpr (le_top : (0 : ℕ∞) ≤ ⊤))).comp x
        (f := fun z : Plane => z - centers μ j t) (contDiffAt_id.sub contDiffAt_const))
  have hq : ContDiffAt ℝ 0 (correction
      (regularPointStream ε (fun j => centers μ j t) i (fun z => P (t, z)))
      (centers μ i t) (θ t) (ε i) (Ω t)) y := contDiffAt_correction hp
  exact (((contDiffAt_id.norm_sq ℝ).pow 12).mul
    ((contDiffAt_const (c := ((2 * 12 : ℕ) : ℝ))).mul hq).exp).continuousAt

/-- The temporal contribution of the SAME actual centered rotating
density. Its quadratic time coefficient is derived from the actual
centroid dynamics, not supplied as a moment-growth assumption. -/
theorem actual_integral_bound_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (P : SpaceTime → ℝ)
    (c a : ℝ → Plane) (θ Ω : ℝ → ℝ) (t : ℝ)
    (hε : ∀ j, |ε j| = 1)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x)
    (hmass : ∀ j, (∫ x : Plane, μ j t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r ell η Cvar A B H : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hCvar : 0 ≤ Cvar) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hH0 : 0 ≤ H)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ j t) r → μ j t x = 0)
    (hsep : ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hvar : (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2)
    (hb : ∀ j, HasDerivAt (centers μ j) (centroidRate (μ j) u t) t)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω (deriv Ω t) t)
    (I : ι → Set ℝ) (hI : ∀ j, IsOpen (I j)) (htI : ∀ j, t ∈ I j)
    (hV : ∀ j, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (I j ×ˢ Metric.ball (centers μ j t) (2 * r)))
    (hG : ∀ j, ContDiffOn ℝ 1
      (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      (I j ×ˢ Metric.ball (centers μ j t) (2 * r)))
    (hSlice : ∀ j s, s ∈ I j → ContDiffOn ℝ (⊤ : ℕ∞)
      (ClusterVarianceDynamics.exteriorField ε μ u s) (Metric.ball (centers μ j t) (2 * r)))
    (hdiv : ∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
      LinearMap.trace ℝ Plane (spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (s,x)).toLinearMap = 0)
    (hP : ∀ j s, s ∈ I j → DifferentiableOn ℝ (fun x => P (s,x))
      (Metric.ball (centers μ j t) (2 * r)))
    (hstream : ∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
      perp (gradient (fun z : Plane => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x)
    (hA : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A)
    (hB : ∀ i j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) (t, x)‖ ≤ B)
    (hH : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H)
    (i : ι) {R : ℝ} (hR : 0 < R) (hRr : R < r) (hR1 : R ≤ 1)
    (hsR : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0) :
    let ν := CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t)
    let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
    let F := adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12
    let C := boundConstant (Fintype.card ι) ell Cvar
    let k := cost η A B H (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)
    Integrable (fun y : Plane => ν y * F y) volume ∧
      Integrable (fun y : Plane => ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y)) volume ∧
      0 ≤ adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) ∧
      |∫ y : Plane, ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y)| ≤
        24 * C * k * R ^ 2 * adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) ∧
      |∫ y : Plane, ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y)| ≤
        24 * C * k * adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) := by
  let ν := CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t)
  let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
  let F := adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12
  let C := boundConstant (Fintype.card ι) ell Cvar
  let k := cost η A B H (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)
  have hνTop : MemLp ν ⊤ volume := (CenteredRotatingDensity.memLp_density_iff _ _ _ _).mpr (hTop i)
  have hνpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν y :=
    (CenteredRotatingDensity.coordinates_measurePreserving (centers μ i t) (θ t)).quasiMeasurePreserving.ae (hpos i)
  have hνs := CenteredRotatingDensity.ae_support_closedBall hsR (θ t)
  have hC : 0 ≤ C := boundConstant_nonneg (Nat.cast_nonneg _) hell hCvar
  have hk : 0 ≤ k := by
    dsimp only [k, cost]
    have hW := (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg
    positivity
  have hF0 (y : Plane) : 0 ≤ F y := by dsimp only [F, adaptedPower]; positivity
  have hFc : ContinuousOn F (Metric.closedBall (0 : Plane) R) := by
    intro y hy
    have hyn : ‖y‖ < r := (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt hRr
    exact (continuousAt_actualPower ε μ P θ Ω t i hell (by linarith) (hsep i) (hP i t (htI i)) hyn).continuousWithinAt
  have hqc : ContinuousOn (timeRate ε μ u P c a θ Ω i t) (Metric.closedBall (0 : Plane) R) := by
    intro y hy
    have hyn : ‖y‖ < r := (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt hRr
    exact (continuousAt_timeRate ε μ u P c a θ Ω t i hell (by linarith) (hsep i) (hI i) (htI i) (hV i) (hG i) (hSlice i) (hdiv i) hyn).continuousWithinAt
  have hbnd (y : Plane) (hy : y ∈ Metric.closedBall (0 : Plane) R) :
      |timeRate ε μ u P c a θ Ω i t y| ≤ C * k * ‖y‖ ^ 2 := by
    have hyn : ‖y‖ < r := (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt hRr
    exact (time_bound_at ε μ u P c a θ Ω t hε h1 hTop hpos hmass hu hspeed hr hell hrl hCvar hA0 hB0 hH0
      hs hsep hvar hb hθ hΩ I hI htI hV hG hSlice hdiv hP hstream hA hB hH i hyn).2
  have hh := AdaptedTemporalMoment.integral_temporal_bound hνTop hνpos hνs hFc hqc hF0 hC hk hbnd
  refine ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hh.2.2.2.trans ?_⟩
  have hR2 : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - R)]
  have hm : 0 ≤ adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) := hh.2.2.1
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 24 * C * k by positivity)) hm
  simpa only [mul_one, adaptedMoment, F, C, k, ν, S] using hp


end EulerLean.Patch.MatchingAdaptedTemporalMomentC1
