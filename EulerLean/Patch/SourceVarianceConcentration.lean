import EulerLean.Patch.IntervalVarianceConcentration
import EulerLean.Patch.VarianceConcentrationThreshold
import EulerLean.Patch.ClusterSupportTube

/-!
# Original-time variance concentration from actual local stream data

Source: the quadratic concentration step of Section 7. One core threshold
precedes all physical intervals and transported data. Actual centroid AC
constructs a common compact support tube; the open scalar domain is the
union of the supplied source neighborhoods. The preserved genuine density
height supplies nonnegative logarithmic deficits before the variance is
separated from the full energy/deficit estimate. No compact-tube, global
stream, current-density or concentration oracle is input.
-/

noncomputable section
namespace EulerLean.Patch.SourceVarianceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- One fixed small-core threshold gives both the full actual corrected
energy estimate and its genuine variance consequence for every physical
time. The provided local scalar P is retained throughout. -/
theorem exists_core_threshold {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ η₀ < r ∧
      ∀ {η T R : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (_hR : 0 < R) (_hRr : R < r)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (P : ℝ × Plane → ℝ)
    (J : ℝ → ι → Set ℝ) (_hJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, IsOpen (J t i))
    (_htJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, t ∈ J t i)
    (_hV : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (J t i ×ˢ Metric.ball (centers μ i t) (2 * r)))
    (_hdiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ i s, s ∈ J t i →
      ∀ x ∈ Metric.ball (centers μ i t) (2 * r), LinearMap.trace ℝ Plane
        (MaterialStreamHessian.spatialJacobian
          (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (s, x)).toLinearMap = 0)
    (_hP : ∀ t ∈ Icc (0 : ℝ) T, ∀ i s, s ∈ J t i →
      ∀ x ∈ Metric.ball (centers μ i t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (_hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ i s, s ∈ J t i →
      ∀ x ∈ Metric.ball (centers μ i t) (2 * r), perp (gradient (fun y : Plane => P (s, y)) x) =
        ClusterVarianceDynamics.exteriorField ε μ u s x)
    (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T))) (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hW : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) (2 * r) →
      ‖fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) (t, x)‖ ≤ B t)
    (_hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0),
      ∀ t ∈ Icc (0 : ℝ) T,
        (∑ i, (variance (μ i t) + deficit η (μ i t))) +
            |RigidClusterEnergyTransport.energy η ε μ P Ω t| ≤
          VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
        (∑ i, variance (μ i t)) ≤
          VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
        ∀ i, 0 ≤ deficit η (μ i t) := by
  obtain ⟨η₀, hη₀, hη01, hη0r, hsmall⟩ :=
    VarianceConcentrationThreshold.exists_threshold hr (Fintype.card ι) ell C0
  refine ⟨η₀, hη₀, hη01, hη0r, ?_⟩
  intro η T R hη hηη hT hR hRr ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hμ hu U hU hspeed hs hsep P J hJ htJ
    hV hdiv hP hstream A B H c a Ω hΩ hA hB hH hW hA0 hB0 hH0 hsup hDA hDB hbudgeti hbudget
  let b := centers μ
  let S : Set (ℝ × Plane) := ⋃ t ∈ Icc (0 : ℝ) T, ⋃ i : ι,
    J t i ×ˢ Metric.ball (b i t) (2 * r)
  let K := ClusterSupportTube.tube b T R
  have hS : IsOpen S := isOpen_iUnion fun t => isOpen_iUnion fun ht =>
    isOpen_iUnion fun i => (hJ t ht i).prod Metric.isOpen_ball
  have hJS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      J t i ×ˢ Metric.ball (b i t) (2 * r) ⊆ S := by
    intro p hp
    exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, mem_iUnion.mpr ⟨i, hp⟩⟩⟩
  have hPC : ContDiffOn ℝ 3 P S := by
    intro p hp
    obtain ⟨t, hp⟩ := mem_iUnion.mp hp
    obtain ⟨ht, hp⟩ := mem_iUnion.mp hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact (hP t ht i p.1 hi.1 p.2 hi.2).contDiffWithinAt
  have hVS : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) S := by
    intro p hp
    obtain ⟨t, hp⟩ := mem_iUnion.mp hp
    obtain ⟨ht, hp⟩ := mem_iUnion.mp hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact ((hV t ht i).contDiffAt (((hJ t ht i).prod Metric.isOpen_ball).mem_nhds hi)).contDiffWithinAt
  have hdivS (p : ℝ × Plane) (hp : p ∈ S) : LinearMap.trace ℝ Plane
      (MaterialStreamHessian.spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) p).toLinearMap = 0 := by
    obtain ⟨t, hp⟩ := mem_iUnion.mp hp
    obtain ⟨ht, hp⟩ := mem_iUnion.mp hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hdiv t ht i p.1 hi.1 p.2 hi.2
  have hstreamS (p : ℝ × Plane) (hp : p ∈ S) :
      perp (gradient (fun y : Plane => P (p.1, y)) p.2) = ClusterVarianceDynamics.exteriorField ε μ u p.1 p.2 := by
    obtain ⟨t, hp⟩ := mem_iUnion.mp hp
    obtain ⟨ht, hp⟩ := mem_iUnion.mp hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hstream t ht i p.1 hi.1 p.2 hi.2
  have hb (i : ι) : AbsolutelyContinuousOnInterval (b i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1
  have hK : IsCompact K := ClusterSupportTube.isCompact_tube hT.le hb
  have hKS : K ⊆ S := ClusterSupportTube.tube_subset hRr (by
    intro t ht i x hx
    exact hJS t ht i ⟨htJ t ht i, Metric.ball_subset_ball (by linarith : r ≤ 2 * r) hx⟩)
  have hTube := ClusterSupportTube.ae_support_tube hs
  have hCenters (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, b i t) ∈ K :=
    ClusterSupportTube.centers_mem_tube b hR.le ht i
  have hsr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (b i t) r → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRr)))
  have hηr : η < r := hηη.trans hη0r
  have hbnd := IntervalVarianceConcentration.interval_bound hT.le hη hηr hell hrl hC0 hCinit
    ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc hinit hμ hu hU hspeed
    hsr (fun t ht i j hji => hsep t ht i j hji.symm)
    hK hS hKS hPC hTube hCenters hVS hdivS hstreamS J hJ htJ hJS
    A B H c a hΩ hA hB hH hW hA0 hB0 hH0 hsup hDA hDB hbudgeti hbudget
    (hsmall η hη hηη).2.1 (hsmall η hη hηη).2.2
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hheight' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), μ i t x ≤ (Real.pi * η ^ 2)⁻¹ := by
    have heq := ((hflow.inverse_at t ht).transport_iff (μ i t) (μ₀ i)).mp (htransport i t ht)
    filter_upwards [heq, (hflow.inverse_at t ht).inverse_measurePreserving.quasiMeasurePreserving.ae
      (hheight i)] with x hx hh
    rw [hx]
    exact hh
  have hD0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : 0 ≤ deficit η (μ i t) :=
    BallRearrangement.deficit_nonneg hη (hp t ht i).1 (hp t ht i).2.2.1 (hheight' t ht i)
      (hp t ht i).2.2.2 (LogarithmicTaylor.ae_support_origin (hsr t ht i))
  intro t ht
  refine ⟨hbnd t ht, ?_, hD0 t ht⟩
  have hsum : (∑ i, variance (μ i t)) ≤ ∑ i, (variance (μ i t) + deficit η (μ i t)) :=
    Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (hD0 t ht i)
  exact hsum.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hbnd t ht))

end EulerLean.Patch.SourceVarianceConcentration
