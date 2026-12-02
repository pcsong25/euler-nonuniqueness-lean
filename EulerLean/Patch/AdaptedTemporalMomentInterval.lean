import EulerLean.Patch.AdaptedTemporalMoment

/-!
# Original-time temporal adapted moment bound

Source: PDF pp.78--79, the temporal term in (7.7). The SAME physical
interval flow supplies the actual centroid jets and current patch norms.
A single conull time set is chosen before all components. The angle and
rotation are only AC. On the actual density support, genuine derivative
uniqueness identifies the literal correction derivative with the actual
rate before integrability and bounds are transferred. This module does
not assume a temporal integrability certificate or a moment equation.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedTemporalMomentInterval

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedInteractionTimeBounds AdaptedTotalTimeBounds ActualAdaptedTimeCost HighMomentInterpolation
open scoped ENNReal Topology

/-- All temporal integrals are genuine, for the actual original-time
rotating density and the unchanged adapted power. The supplied variance
bound is the separate concentration input to the coefficient estimate. -/
theorem integral_temporal_bound_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀ j, MemLp (μ₀ j) 1 volume) (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (hmass : ∀ j, (∫ x : Plane, μ₀ j x) = 1) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (θ Ω : ℝ → ℝ)
    (hθ : AbsolutelyContinuousOnInterval θ 0 T)
    (hθΩ : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), deriv θ t = Ω t)
    (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (hε : ∀ j, |ε j| = 1) {R r ell η Cvar : ℝ}
    (hR : 0 < R) (hRr : R < r) (hR1 : R ≤ 1)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hCvar : 0 ≤ Cvar)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ j t) R → μ j t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hvar : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2)
    (A B H : ℝ → ℝ)
    (hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (J : ℝ → ι → Set ℝ) (hJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsOpen (J t j))
    (htJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, t ∈ J t j)
    (hV : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (J t j ×ˢ Metric.ball (centers μ j t) (2 * r)))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
      ∀ x ∈ Metric.ball (centers μ j t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
      ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
        perp (gradient (fun z : Plane => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A t)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t j) (t, x)‖ ≤ B t)
    (hH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H t) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
      let ν := CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t)
      let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
      let F := adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12
      let qdot := fun y : Plane => deriv (fun s => totalCorrection ε (centers μ) θ Ω P i s y) t
      let C := boundConstant (Fintype.card ι) ell Cvar
      let k := cost η (A t) (B t) (H t) (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)
      Integrable (fun y : Plane => ν y * F y) volume ∧
        Integrable (fun y : Plane => ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y)) volume ∧
        Integrable (fun y : Plane => ν y * (24 * F y * qdot y)) volume ∧
        0 ≤ adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) ∧
        |∫ y : Plane, ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y)| ≤
          24 * C * k * R ^ 2 * adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) ∧
        |∫ y : Plane, ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y)| ≤
          24 * C * k * adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) ∧
        |∫ y : Plane, ν y * (24 * F y * qdot y)| ≤
          24 * C * k * R ^ 2 * adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) ∧
        |∫ y : Plane, ν y * (24 * F y * qdot y)| ≤
          24 * C * k * adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t) ∧
        (∫ y : Plane, ν y * (24 * F y * qdot y)) =
          ∫ y : Plane, ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y) := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport j)
      (h1 j) (hTop j) (hpos j) (hmass j) ht
  have hcent (j : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport j)
    (memLp_one_iff_integrable.mp (h1 j)) (hc j) (hμ j) hu hU hspeed
  have hΩHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hθHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt θ (Ω t) t := by
    filter_upwards [hθ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      hθΩ, ae_restrict_mem measurableSet_Ioo] with t ht heq htm
    rw [← heq]
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  filter_upwards [ae_all_iff.mpr (fun j => (hcent j).2.2.1), hΩHD, hθHD,
    hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t hbt hΩt hθt hut htm
  have ht := Ioo_subset_Icc_self htm
  have hsr (j : ι) : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ j t) r → μ j t x = 0 := by
    filter_upwards [hs t ht j] with x hx
    intro hout
    apply hx
    intro hin
    apply hout
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRr)
  have htime (i : ι) (y : Plane) (hy : ‖y‖ < r) :=
    time_bound_at ε μ u P c a θ Ω t hε (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1)
      (fun j => (hp t ht j).2.2.1) (fun j => (hp t ht j).2.2.2) hut (hspeed t ht) hr hell hrl
      hCvar (hA0 t ht) (hB0 t ht) (hH0 t ht) hsr (hsep t ht) (hvar t ht) hbt hθt hΩt
      (J t) (hJ t ht) (htJ t ht) (hV t ht) (hP t ht) (hstream t ht) (hA t ht) (hB t ht) (hH t ht) i hy
  intro i
  let ν := CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t)
  let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
  let F := adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12
  let qdot := fun y : Plane => deriv (fun s => totalCorrection ε (centers μ) θ Ω P i s y) t
  have hh := AdaptedTemporalMoment.actual_integral_bound_at ε μ u P c a θ Ω t hε
    (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1)
    (fun j => (hp t ht j).2.2.1) (fun j => (hp t ht j).2.2.2) hut (hspeed t ht) hr hell hrl
    hCvar (hA0 t ht) (hB0 t ht) (hH0 t ht) hsr (hsep t ht) (hvar t ht) hbt hθt hΩt
    (J t) (hJ t ht) (htJ t ht) (hV t ht) (hP t ht) (hstream t ht) (hA t ht) (hB t ht) (hH t ht)
    i hR hRr hR1 (hs t ht i)
  have hνs := CenteredRotatingDensity.ae_support_closedBall (hs t ht i) (θ t)
  have heq : (fun y : Plane => ν y * (24 * F y * qdot y)) =ᵐ[volume]
      (fun y : Plane => ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y)) := by
    filter_upwards [hνs] with y hy
    by_cases hin : y ∈ Metric.closedBall (0 : Plane) R
    · have hyn : ‖y‖ < r :=
        (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hin).trans_lt hRr
      exact congrArg (fun z : ℝ => ν y * (24 * F y * z)) (htime i y hyn).1.deriv
    · simp only [show ν y = 0 from hy hin, zero_mul]
  have hqi : Integrable (fun y : Plane => ν y * (24 * F y * qdot y)) volume := hh.2.1.congr heq.symm
  have hei := integral_congr_ae heq
  refine ⟨hh.1, hh.2.1, hqi, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2, ?_, ?_, hei⟩
  · rw [hei]
    exact hh.2.2.2.1
  · rw [hei]
    exact hh.2.2.2.2

end EulerLean.Patch.AdaptedTemporalMomentInterval
