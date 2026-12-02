import EulerLean.Patch.AdaptedSourceRateBound
import EulerLean.Patch.IntervalAdaptedMomentTransport

/-!
# The actual transported adapted-moment differential inequality

Source: (7.7), PDF pp.78--79. One radius and constant are fixed before
all time intervals, physical patches and eta. Actual original-time
material FTC supplies the moment AC and rate L1. The selected-time
three-term theorem supplies the quantitative estimate after the SAME
flow gives the true centroid and angular jets on one common conull time
set. The variance concentration premise remains explicit here; no moment
law, term-integrability certificate or desired rate inequality is input.
-/

noncomputable section
namespace EulerLean.Patch.TransportedAdaptedMomentRate

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedParameterScalar ActualAdaptedTimeCost HighMomentInterpolation
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The natural physical moment has true AC/FTC and the actual source
rate bound. Its equality with the rotating-density adapted moment holds
at every physical time, and every such moment is nonnegative. -/
theorem source_uniform_moment_transport {ell r A0 Ω0 Cvar : ℝ}
    (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) (hCvar : 0 ≤ Cvar) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ R ≤ 1 ∧ ∃ C > 0,
      ∀ {T : ℝ} (_hT : 0 < T)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (_h1 : ∀ j, MemLp (μ₀ j) 1 volume) (_hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (_hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (_hmass : ∀ j, (∫ x : Plane, μ₀ j x) = 1) (_hc : ∀ j, HasCompactSupport (μ₀ j))
    (_hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (θ Ω : ℝ → ℝ)
    (_hθ : AbsolutelyContinuousOnInterval θ 0 T)
    (_hθΩ : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), deriv θ t = Ω t)
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hε : ∀ j, |ε j| = 1) {η : ℝ} (_hη : 0 ≤ η) (_hη1 : η ≤ 1)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ j t) R → μ j t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (_hvar : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2)
    (A B H : ℝ → ℝ)
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hAA0 : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A0)
    (_hΩbound : ∀ t ∈ Icc (0 : ℝ) T, |Ω t| ≤ Ω0)
    (J : ℝ → ι → Set ℝ) (_hJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsOpen (J t j))
    (_htJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, t ∈ J t j)
    (_hV : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (J t j ×ˢ Metric.ball (centers μ j t) (2 * r)))
    (_hP : ∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
      ∀ x ∈ Metric.ball (centers μ j t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (_hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
      ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
        perp (gradient (fun z : Plane => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x)
    (_hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A t)
    (_hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t j) (t, x)‖ ≤ B t)
    (_hH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H t),
      let α := parameterPath (centers μ) θ Ω
      let m := fun i => ParameterScalarTransport.moment (scalar ε i P) α (μ i)
      let q := fun i => ParameterScalarTransport.rate (scalar ε i P) α (μ i) u
      (∀ i, Integrable (fun x : Plane => μ₀ i x * scalar ε i P (α 0, x)) volume ∧
        Integrable (q i) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
        AbsolutelyContinuousOnInterval (m i) 0 T ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          Integrable (fun x : Plane => μ i t x * scalar ε i P (α t, x)) volume ∧
          m i t = (∫ x : Plane, μ₀ i x * scalar ε i P (α 0, x)) + ∫ s in 0..t, q i s ∧
          let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
          Integrable (fun y : Plane => CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t) y *
            adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12 y) volume ∧
          m i t = adaptedMoment (CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t))
            S (centers μ i t) (θ t) (ε i) (Ω t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ m i t) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (m i) (q i t) t ∧
        Integrable (fun x : Plane => μ i t x * fderiv ℝ (scalar ε i P) (α t, x) (deriv α t, u t x)) volume ∧
        |q i t| ≤ C * η * (1 + η * H t) * m i t ^ (7 / 8 : ℝ) +
          C * cost η (A t) (B t) (H t) (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t) * m i t) := by
  obtain ⟨R, hR, hRr, hRell, hR1, C, hC, hRate⟩ :=
    AdaptedSourceRateBound.source_uniform_rate_bound (ι := ι) hell hr hrl hA0 hΩ0 hCvar
  have hRr' : R < r := hRr.trans_lt (half_lt_self hr)
  refine ⟨R, hR, hRr, hRell, hR1, C, hC, ?_⟩
  intro T hT ε μ μ₀ u X Y hflow htransport h1 hTop hpos hmass hc hμ hu U hU hspeed
    P c a θ Ω hθ hθΩ hΩ hε η hη hη1 hs hsep hvar A B H hA0' hB0 hH0 hAA0 hΩbound
    J hJ htJ hV hP hstream hDA hDB hDH
  let b := centers μ
  let α := parameterPath b θ Ω
  let m := fun i => ParameterScalarTransport.moment (scalar ε i P) α (μ i)
  let q := fun i => ParameterScalarTransport.rate (scalar ε i P) α (μ i) u
  let S : Set (ℝ × Plane) := ⋃ t ∈ Icc (0 : ℝ) T, ⋃ j : ι,
    J t j ×ˢ Metric.ball (b j t) (2 * r)
  have hS : IsOpen S := isOpen_iUnion fun t => isOpen_iUnion fun ht =>
    isOpen_iUnion fun j => (hJ t ht j).prod Metric.isOpen_ball
  have hPC : ContDiffOn ℝ 3 P S := by
    intro p hp
    obtain ⟨t, hp⟩ := mem_iUnion.mp hp
    obtain ⟨ht, hp⟩ := mem_iUnion.mp hp
    obtain ⟨j, hpj⟩ := mem_iUnion.mp hp
    exact (hP t ht j p.1 hpj.1 p.2 hpj.2).contDiffWithinAt
  have hTube (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : ‖x - b i t‖ < r) : (t, x) ∈ S := by
    exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, mem_iUnion.mpr ⟨i,
      ⟨htJ t ht i, Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)⟩⟩⟩⟩
  have hTest (i : ι) := IntervalAdaptedMomentTransport.moment_transport hT hflow ε μ μ₀
    htransport (fun j => memLp_one_iff_integrable.mp (h1 j)) hc hμ hu hU hspeed hθ hΩ i
    hr hell hrl hRr' (fun t ht => hs t ht i) (fun t ht => hsep t ht i)
    hS hPC (hTube i)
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
  refine ⟨fun i => ⟨(hTest i).1, (hTest i).2.1, (hTest i).2.2.1, (hTest i).2.2.2.2⟩, ?_, ?_⟩
  · intro t ht i
    exact integral_nonneg_of_ae ((hp t ht i).2.2.1.mono fun x hx =>
      mul_nonneg hx (by unfold scalar adaptedPower; positivity))
  · filter_upwards [ae_all_iff.mpr (fun j => (hcent j).2.2.1), hΩHD, hθHD,
      hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_all_iff.mpr (fun i => (hTest i).2.2.2.1),
      ae_restrict_mem measurableSet_Ioo] with t hbt hΩt hθt hut hdt htm
    have ht := Ioo_subset_Icc_self htm
    intro i
    have hh := hRate ε μ u P c a θ Ω t η (A t) (B t) (H t) U hε
      (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1)
      (fun j => (hp t ht j).2.2.1) (fun j => (hp t ht j).2.2.2) hut (hspeed t ht)
      hη hη1 (hA0' t ht) (hAA0 t ht) (hB0 t ht) (hH0 t ht) (hΩbound t ht)
      (hs t ht) (hsep t ht) (hvar t ht) hbt hθt hΩt (J t) (hJ t ht) (htJ t ht)
      (hV t ht) (hP t ht) (hstream t ht) (hDA t ht) (hDB t ht) (hDH t ht) i
    have heq := ((hTest i).2.2.2.2 t ht).2.2.2
    change ParameterScalarTransport.moment (scalar ε i P) (parameterPath (centers μ) θ Ω) (μ i) t =
      adaptedMoment (CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t))
        (regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x)))
        (centers μ i t) (θ t) (ε i) (Ω t) at heq
    refine ⟨hdt i, hh.1, ?_⟩
    change |q i t| ≤ _
    rw [heq]
    exact hh.2.2.2

end EulerLean.Patch.TransportedAdaptedMomentRate
