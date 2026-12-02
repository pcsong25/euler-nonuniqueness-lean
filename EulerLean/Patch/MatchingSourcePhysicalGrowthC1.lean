import EulerLean.Patch.MatchingSourceVarianceConcentrationC1
import EulerLean.Patch.MatchingSourcePhysicalMomentGrowthC1

/-!
# Actual physical growth with variance concentration derived first

Source: PDF pp.77--79, (7.4)--(7.8). The original source concentration
constant is fixed before all physical intervals, scales and histories.
The SAME original flow, initial quadratic/height hypotheses, prescribed
potential and source budget derive CURRENT variance concentration.
Only then is the genuine physical moment producer called, once.

Closed spatial smoothness and divergence of the original exterior are
derived from spatial matching to the same smooth Pe slices. Actual
joint C1 and material caps remain strictly INTERIOR. There is no current
variance, energy law, angle, radius comparison, endpoint time jet or
global rate premise; all constants precede the elapsed interval/data.
-/

noncomputable section
namespace EulerLean.Patch.MatchingSourcePhysicalGrowthC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open MaterialStreamHessian
open scoped ENNReal Topology

private theorem spatial_properties {P : Plane → ℝ} {V : Plane → Plane} {S : Set Plane}
    (hS : IsOpen S) (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hmatch : ∀ x ∈ S, perp (gradient P x) = V x) :
    ContDiffOn ℝ (⊤ : ℕ∞) V S ∧
      ∀ x ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ V x).toLinearMap = 0 := by
  have hEq : EqOn (ConvectionIntegration.streamTest P) V S := hmatch
  refine ⟨(ConvectionIntegration.contDiff_streamTest hP).contDiffOn.congr
    (fun x hx => (hmatch x hx).symm), ?_⟩
  intro x hx
  have he : V =ᶠ[𝓝 x] ConvectionIntegration.streamTest P := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact (hEq hy).symm
  rw [he.fderiv_eq]
  exact ConvectionIntegration.trace_fderiv_streamTest hP x

theorem exists_constants {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ R ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < r ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
        (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
        {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
        (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
        (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
        (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
        (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
        (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
        (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
        {spre : ℝ} (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
        (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
          Cinit * (η * (1 + spre)) ^ 8)
        (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        (_hu : AEStronglyMeasurable (Function.uncurry u)
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
        (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
        (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
        (P : ℝ × Plane → ℝ) (_hP : Continuous P)
        (_hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x)))
        (_hDP : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1, x)) p.2))
        (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hG : ∀ i, ContDiffOn ℝ 1
          (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hmatch : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
          perp (gradient (fun z => P (t, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x)
        (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
        (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hWm : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ))
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
        (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
        (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
        (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2*r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ A t)
        (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centers μ j t‖ < 2*r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
              (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t,x)‖ ≤ B t)
        (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2*r →
          ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)‖ ≤ H t)
        (_hBudgetI : Integrable (RotationCost.budget A B H
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω)
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0),
        (∀ t ∈ Icc (0 : ℝ) T,
          (∑ i, (variance (μ i t) + deficit η (μ i t))) +
              |RigidClusterEnergyTransport.energy η ε μ P Ω t| ≤
            VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
          (∑ i, variance (μ i t)) ≤
            VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
          ∀ i, 0 ≤ deficit η (μ i t)) ∧
        ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
          Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
          0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
          (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 := by
  let Cvar := VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit
  have hCvar : 0 ≤ Cvar := VarianceConcentration.boundConstant_nonneg (Nat.cast_nonneg _) hell hC0 hCinit
  obtain ⟨R, hR, hRhalf, hRell, hR1, C, hC, hPhysical⟩ :=
    MatchingSourcePhysicalMomentGrowthC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit hCvar
  obtain ⟨η₀, hη₀, hη01, hη0r, hConc⟩ :=
    MatchingSourceVarianceConcentrationC1.exists_core_threshold (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨R, hR, hRhalf, hRell, hR1, η₀, hη₀, hη01, hη0r, C, hC, ?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hμ hu U hU hspeed hs hsep P hP hPSlice hDP hV hG hmatch
    A B H c a Ω hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hRr : R < r := hRhalf.trans_lt (half_lt_self hr)
  have hη1 : η ≤ 1 := (hηη.trans hη01).le
  have hSpatial (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    spatial_properties Metric.isOpen_ball (hPSlice t) (hmatch i t ht)
  have hConcActual := hConc hη hηη hT hR hRr ε μ μ₀ hε hεsum hflow htransport h1 hTop
    hpos hheight hmass hc hinit hμ hu hU hspeed hs hsep P hP hPSlice hV hG
    (fun i t ht => (hSpatial i t (Ioo_subset_Icc_self ht)).1)
    (fun i t ht => (hSpatial i t (Ioo_subset_Icc_self ht)).2) hmatch A B H c a hΩ
    hAm hBm hHm hWm hA0 hB0 ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht)
    hsup hDA hDB hBudgetI hBudget
  have hεabs (i : ι) : |ε i| = 1 := by
    have hh : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      PointEnergyVelocity.pointVelocity ε (centers μ) P t =
        PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
          (ClusterVarianceDynamics.exteriorField ε μ u) t :=
    PrescribedExteriorTransport.pointVelocity_eq_source ε (centers μ) P
      (ClusterVarianceDynamics.exteriorField ε μ u) t
      (fun i => hmatch i t ht _ (Metric.mem_ball_self (by positivity)))
  have hBPe (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i j : ι) (x : Plane)
      (hx : ‖x - centers μ j t‖ < 2*r) :
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) (t,x)‖ ≤ B t := by
    rw [hPoint t (Ioo_subset_Icc_self ht)]
    exact hDB t ht i j x hx
  refine ⟨hConcActual, ?_⟩
  exact hPhysical hT ε μ μ₀ hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed
    P c a Ω hΩ hεabs hη hη1 hpre htime hinit24 hs
    (fun t ht i j hij => hsep t ht i j hij.symm) (fun t ht => (hConcActual t ht).2.1)
    A B H hA0 hB0 hH0 (fun t ht => by linarith [hsup t ht, abs_nonneg (Ω t)])
    (fun t ht => by linarith [hsup t ht, hA0 t ht]) hP hPSlice hDP hV hG
    (fun i t ht => (hSpatial i t ht).1) (fun i t ht => (hSpatial i t ht).2) hmatch hDA hBPe hDH
    hAm hBm hHm hWm hBudgetI hBudget

end EulerLean.Patch.MatchingSourcePhysicalGrowthC1
