import EulerLean.Patch.ActualAdaptedTimeCost
import EulerLean.Patch.HighMomentInterpolation
import EulerLean.Patch.CenteredRotatingDensity

/-!
# The actual temporal contribution to the adapted moment

Source: PDF pp.78--79, the temporal term preceding (7.7). Fixed-slice
continuity follows from the literal interaction and exterior formulas.
Only the original exterior scalar has joint C3 regularity; no joint C2
time regularity of the moving finite point stream is imposed. Genuine
weighted integrability precedes the integral estimate.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedTemporalMoment

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedInteractionTimeBounds AdaptedTotalTimeBounds ActualAdaptedTimeCost HighMomentInterpolation
open scoped ENNReal Topology

theorem continuousAt_interactionRate {a y : Plane} (hay : a + y ≠ 0) (v : Plane) :
    ContinuousAt (fun z : Plane => interactionRate a z v) y := by
  have hG : ContDiffAt ℝ 2 G0 (a + y) := (contDiffAt_G0 hay).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hD := (hG.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((hD.comp (continuousAt_const.add continuousAt_id)).clm_apply continuousAt_const).sub
    continuousAt_const |>.sub ((fderiv ℝ (fderiv ℝ G0) a v).continuous.continuousAt)

theorem continuousAt_correctionRate {P : SpaceTime → ℝ} {b y : Plane} {θ ε Ω' ω t : ℝ}
    (b' : Plane) (hP : ContDiffAt ℝ 3 P (t, b + rotation (Circle.exp θ) y)) :
    ContinuousAt (correctionRate P b θ ε Ω' ω t b') y := by
  let Q := rotation (Circle.exp θ)
  have hslice : ContDiffAt ℝ 2 (fun x : Plane => P (t, x)) (b + Q y) :=
    (hP.of_le (by norm_num)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hM : ContDiffAt ℝ 0 (materialScalar P t b') (b + Q y) := by
    exact (((hP.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).comp
      (b + Q y) (contDiffAt_const.prodMk contDiffAt_id))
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
    (hP : ∀ x : Plane, ‖x - centers μ i t‖ < 2 * r → ContDiffAt ℝ 3 P (t, x))
    {y : Plane} (hy : ‖y‖ < r) : ContinuousAt (timeRate ε μ u P c a θ Ω i t) y := by
  have hp : ContinuousAt (clusterRate ε (centers μ) θ i t
      (relativeVelocity ε μ P c a Ω t) (centroidDefect ε μ u P t)) y := by
    apply tendsto_finsetSum
    intro j hj
    have ha : ell ≤ ‖rotatedGap θ (centers μ i) (centers μ j) t‖ := by
      simpa only [rotatedGap, LinearIsometryEquiv.norm_map] using hsep j (Finset.mem_erase.mp hj).1
    have hay := separated_add_lower hell ha (hy.le.trans hrl)
    exact continuousAt_const.mul (continuousAt_interactionRate
      (norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < ell / 2) hay)) _)
  have hx : ‖centers μ i t + rotation (Circle.exp (θ t)) y - centers μ i t‖ < 2 * r := by
    simp only [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    have hr := (norm_nonneg y).trans_lt hy
    linarith
  exact hp.add (continuousAt_correctionRate _ (hP _ hx))

theorem continuousAt_actualPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : SpaceTime → ℝ)
    (θ Ω : ℝ → ℝ) (t : ℝ) (i : ι) {ell r : ℝ}
    (hell : 0 < ell) (hrl : r ≤ ell / 2)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hP : ∀ x : Plane, ‖x - centers μ i t‖ < 2 * r → ContDiffAt ℝ 3 P (t, x))
    {y : Plane} (hy : ‖y‖ < r) :
    ContinuousAt (adaptedPower (regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x)))
      (centers μ i t) (θ t) (ε i) (Ω t) 12) y := by
  let x := centers μ i t + rotation (Circle.exp (θ t)) y
  have hx : ‖x - centers μ i t‖ < 2 * r := by
    dsimp only [x]
    simp only [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    have hr := (norm_nonneg y).trans_lt hy
    linarith
  have hp : ContDiffAt ℝ 2 (regularPointStream ε (fun j => centers μ j t) i (fun z => P (t, z))) x := by
    apply ContDiffAt.add _ (((hP x hx).of_le (by norm_num)).comp x
      (contDiffAt_const.prodMk contDiffAt_id))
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
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp x
        (f := fun z : Plane => z - centers μ j t) (contDiffAt_id.sub contDiffAt_const))
  have hq : ContDiffAt ℝ 2 (correction
      (regularPointStream ε (fun j => centers μ j t) i (fun z => P (t, z)))
      (centers μ i t) (θ t) (ε i) (Ω t)) y := contDiffAt_correction hp
  exact (((contDiffAt_id.norm_sq ℝ).pow 12).mul
    ((contDiffAt_const (c := ((2 * 12 : ℕ) : ℝ))).mul hq).exp).continuousAt

/-- A compactly supported weighted temporal density is genuinely L1
before its integral is estimated. No global measurability of q is needed. -/
theorem integral_temporal_bound {ν F q : Plane → ℝ} {R C k : ℝ}
    (hTop : MemLp ν ⊤ volume) (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν y)
    (hs : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ν y = 0)
    (hF : ContinuousOn F (Metric.closedBall (0 : Plane) R))
    (hq : ContinuousOn q (Metric.closedBall (0 : Plane) R))
    (hF0 : ∀ y, 0 ≤ F y) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hb : ∀ y ∈ Metric.closedBall (0 : Plane) R, |q y| ≤ C * k * ‖y‖ ^ 2) :
    Integrable (fun y : Plane => ν y * F y) volume ∧
      Integrable (fun y : Plane => ν y * (24 * F y * q y)) volume ∧
      0 ≤ (∫ y : Plane, ν y * F y) ∧
      |∫ y : Plane, ν y * (24 * F y * q y)| ≤ 24 * C * k * R ^ 2 * ∫ y : Plane, ν y * F y := by
  have hi : Integrable (fun y : Plane => ν y * F y) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs hF
  have hqi : Integrable (fun y : Plane => ν y * (24 * F y * q y)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs ((continuousOn_const.mul hF).mul hq)
  have hm : 0 ≤ (∫ y : Plane, ν y * F y) := integral_nonneg_of_ae
    (hpos.mono fun y hy => mul_nonneg hy (hF0 y))
  refine ⟨hi, hqi, hm, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y : Plane, (24 * C * k * R ^ 2) * (ν y * F y) := by
      apply norm_integral_le_of_norm_le (hi.const_mul _)
      filter_upwards [hpos, hs] with y hy hsy
      by_cases hin : y ∈ Metric.closedBall (0 : Plane) R
      · have hR : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hin
        have hR0 := (norm_nonneg y).trans hR
        have hb' := (hb y hin).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg y) hR 2) (mul_nonneg hC hk))
        rw [norm_mul, Real.norm_of_nonneg hy, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 24),
          Real.norm_of_nonneg (hF0 y), Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb' (mul_nonneg (by norm_num) (hF0 y))) hy).trans_eq (by ring)
      · simp only [hsy hin, zero_mul, norm_zero, mul_zero, le_refl]
    _ = _ := integral_const_mul _ _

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
    (hV : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (I j ×ˢ Metric.ball (centers μ j t) (2 * r)))
    (hP : ∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
      perp (gradient (fun z : Plane => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x)
    (hA : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A)
    (hB : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t j) (t, x)‖ ≤ B)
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
  have hlocal (x : Plane) (hx : ‖x - centers μ i t‖ < 2 * r) : ContDiffAt ℝ 3 P (t, x) :=
    hP i t (htI i) x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  have hFc : ContinuousOn F (Metric.closedBall (0 : Plane) R) := by
    intro y hy
    have hyn : ‖y‖ < r := (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt hRr
    exact (continuousAt_actualPower ε μ P θ Ω t i hell (by linarith) (hsep i) hlocal hyn).continuousWithinAt
  have hqc : ContinuousOn (timeRate ε μ u P c a θ Ω i t) (Metric.closedBall (0 : Plane) R) := by
    intro y hy
    have hyn : ‖y‖ < r := (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt hRr
    exact (continuousAt_timeRate ε μ u P c a θ Ω t i hell (by linarith) (hsep i) hlocal hyn).continuousWithinAt
  have hbnd (y : Plane) (hy : y ∈ Metric.closedBall (0 : Plane) R) :
      |timeRate ε μ u P c a θ Ω i t y| ≤ C * k * ‖y‖ ^ 2 := by
    have hyn : ‖y‖ < r := (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt hRr
    exact (time_bound_at ε μ u P c a θ Ω t hε h1 hTop hpos hmass hu hspeed hr hell hrl hCvar hA0 hB0 hH0
      hs hsep hvar hb hθ hΩ I hI htI hV hP hstream hA hB hH i hyn).2
  have hh := integral_temporal_bound hνTop hνpos hνs hFc hqc hF0 hC hk hbnd
  refine ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hh.2.2.2.trans ?_⟩
  have hR2 : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - R)]
  have hm : 0 ≤ adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) := hh.2.2.1
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 24 * C * k by positivity)) hm
  simpa only [mul_one, adaptedMoment, F, C, k, ν, S] using hp

end EulerLean.Patch.AdaptedTemporalMoment
