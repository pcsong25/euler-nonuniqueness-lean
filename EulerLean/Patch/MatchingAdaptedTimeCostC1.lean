import EulerLean.Patch.MatchingAdaptedTotalTimeBoundsC1
import EulerLean.Patch.ActualAdaptedTimeCost

/-!
# Actual selected-time source cost with matching P and first-order time data

Source PDFp78 and Lemma3.2's FROZEN POINT-velocity material B convention.
The external V is the ORIGINAL ClusterVarianceDynamics.exteriorField.
Current signed rows/probability/carriers/separation and actual variance
bound feed the existing genuine centroid averaging estimate BEFORE the
centroid defect E is bounded. The finite-cluster rate and actual matching
radial exterior derivative retain E*H and the unchanged source absorption
eta^2*(1+H+H^2), W, B, |Omega-prime| and |Omega|*A.

The returned transparent rate is the old actual clusterRate plus ONLY
the fixed queried-base RADIAL correctionRate. HasDerivAt belongs to the
LITERAL original totalCorrection(P), never an assigned scalar or the old
raw timeRate(P). P needs only spatial differentiability and actual stream
matching; no P time jet or joint time-infinity hypothesis enters. Original
centroid jets and the variance conclusion are honest source inputs; this
selected-time producer does not claim their transport/concentration or a
global time budget, physical lifetime or completed manuscript theorem.
-/

noncomputable section
namespace EulerLean.Patch.MatchingAdaptedTimeCostC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedTimeDerivative MaterialStreamHessian
open AdaptedInteractionTimeBounds AdaptedTotalTimeBounds
open ActualAdaptedTimeCost hiding timeRate time_bound_at
open scoped ENNReal Topology

def timeRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (θ Ω : ℝ → ℝ) (i : ι) (t : ℝ) (y : Plane) : ℝ :=
  clusterRate ε (centers μ) θ i t (relativeVelocity ε μ P c a Ω t) (centroidDefect ε μ u P t) y +
    correctionRate (ParametricStreamFunction.stream
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (centers μ i t))
      (centers μ i t) (θ t) (ε i) (deriv Ω t) (Ω t) t (centroidRate (μ i) u t) y

theorem time_bound_at {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    (i : ι) {y : Plane} (hy : ‖y‖ < r) :
    HasDerivAt (fun s => totalCorrection ε (centers μ) θ Ω P i s y) (timeRate ε μ u P c a θ Ω i t y) t ∧
      |timeRate ε μ u P c a θ Ω i t y| ≤ boundConstant (Fintype.card ι) ell Cvar *
        cost η A B H (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t) * ‖y‖ ^ 2 := by
  let V := Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)
  let m : ℝ := Fintype.card ι
  let L := 4 * m / ell ^ 3
  let J := 256 * m / ell ^ 3
  let D := (J + H) * Cvar * η ^ 2
  let W₀ : ℝ := RigidEnergyRateEstimate.defectBound ε μ P c a Ω t
  have hL : 0 ≤ L := by dsimp only [L, m]; positivity
  have hJ : 0 ≤ J := by dsimp only [J, m]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hW₀ : 0 ≤ W₀ := (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg
  have hI0 (j : ι) : 0 ≤ CorrectedEnergyStatic.variance (μ j t) := integral_nonneg_of_ae
    ((hpos j).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIi (j : ι) : CorrectedEnergyStatic.variance (μ j t) ≤ Cvar * η ^ 2 :=
    (Finset.single_le_sum (fun k _ => hI0 k) (Finset.mem_univ j)).trans hvar
  have hcenterStream (j : ι) : perp (gradient (fun x : Plane => P (t, x)) (centers μ j t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ j t) :=
    hstream j t (htI j) _ (Metric.mem_ball_self (by positivity))
  have hspatial (j : ι) (x : Plane) (hx : ‖x - centers μ j t‖ < 2 * r) :
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x := by
    have hsl := hSlice j t (htI j)
    exact (hsl.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_eq_norm] using hx))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hδ (j : ι) : ‖centroidDefect ε μ u P t j‖ ≤ D := by
    have hh := centroidDefect_bound_at ε μ u P t hε h1 hTop hpos hmass hu hspeed hr hell
      (by linarith) hs hsep hcenterStream hspatial hH j
    exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hvar hJ)
      (mul_le_mul_of_nonneg_left (hIi j) hH0)).trans_eq (by dsimp only [D]; ring))
  have hb' (j : ι) : HasDerivAt (centers μ j)
      (a t + Ω t • perp (centers μ j t - c t) + relativeVelocity ε μ P c a Ω t j + centroidDefect ε μ u P t j) t := by
    rw [← centroid_decomposition ε μ u P c a Ω t j]
    exact hb j
  have hE : ‖a t + Ω t • perp (centers μ i t - c t) + relativeVelocity ε μ P c a Ω t i + centroidDefect ε μ u P t i -
      PointEnergyVelocity.pointVelocity ε (centers μ) P t i‖ ≤ D := by
    rw [← centroid_decomposition ε μ u P c a Ω t i]
    exact hδ i
  have hh := MatchingAdaptedTotalTimeBoundsC1.actual_total_time_bound
    (P := P) (V := V) (b := centers μ) (c := c t) (c' := a t)
    (v := PointEnergyVelocity.pointVelocity ε (centers μ) P t i)
    (hI i) i hell hr (by linarith) hW₀ hD hH0 hθ hΩ hb' hε (hsep i)
    (fun j => RigidEnergyRateEstimate.norm_relativeVelocity_le_defect ε μ P c a Ω t j) hδ
    (hV i) (hG i) (hSlice i) (hdiv i) (hP i)
    (fun p hp => hstream i p.1 hp.1 p.2 hp.2) (htI i) hE (hA i) (hB i i) (hH i) hy
  rw [← centroid_decomposition ε μ u P c a Ω t i] at hh
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (coefficient_le hL hJ hCvar hA0 hB0 hH0 hW₀) (sq_nonneg ‖y‖)


end EulerLean.Patch.MatchingAdaptedTimeCostC1
