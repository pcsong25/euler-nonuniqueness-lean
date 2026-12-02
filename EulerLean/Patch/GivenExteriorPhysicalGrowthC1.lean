import EulerLean.Patch.MatchingSourcePhysicalGrowthC1
import EulerLean.Patch.TransportedCompactMatchingStreamC0

/-!
# Physical source concentration from actual exterior data

Source PDF pp.24,76--79. ONE radius, threshold and moment constant are
fixed before all scales, physical intervals, transported data or histories.
The SAME original RLF and genuine closed spatial exterior data construct
ONE compact matching stream. Its actual center matching identifies the
true finite point velocities BEFORE source-defect measurability and the
GENUINE integrated source budget transfer to that constructed stream.

The actual concentration/physical moment producer is called ONCE on this
SAME Pe/flow/density/budget, deriving the ORIGINAL full energy/deficit and
variance bounds and physical24 growth. No stream, current variance,
current moments, energy law, phase, time jet or Pe-dependent budget is an
input. Closed4r exterior C0/spatial smoothness/actualDV C0/divergence and
interior3r C1 velocity/Jacobian remain honest stopped-source assumptions.
Full frozen/receiving material B is required ONLY in the open interval.
Auxiliary cutoff curl is retained; no omega+sigma Euler assertion is made.
This constructs estimates on the given stopped family, not that family.
-/

noncomputable section
namespace EulerLean.Patch.GivenExteriorPhysicalGrowthC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open MaterialStreamHessian
open scoped ENNReal Topology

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
        (_hVC : ∀ i, ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
        (_hVSlice : ∀ i t, t ∈ Icc (0 : ℝ) T →
          ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
            (Metric.ball (centers μ i t) (4*r)))
        (_hGC : ∀ i, ContinuousOn
          (fun p : ℝ × Plane => fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u p.1) p.2)
          {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
        (_hDiv : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (4*r),
          LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0)
        (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hG : ∀ i, ContDiffOn ℝ 1
          (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
        (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hWm : AEStronglyMeasurable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) c a Ω t : ℝ))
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
          (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) c a Ω t : ℝ)) Ω)
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
          (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) c a Ω t : ℝ)) Ω t) ≤ C0),
        ∃ P : ℝ × Plane → ℝ,
          Continuous P ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x))) ∧
          Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2) ∧
          HasCompactSupport P ∧
          (∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
            perp (gradient (fun z => P (t,z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x) ∧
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
  obtain ⟨R,hR,hRhalf,hRell,hR1,η₀,hη₀,hη01,hη0r,C,hC,hGrowth⟩ :=
    MatchingSourcePhysicalGrowthC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨R,hR,hRhalf,hRell,hR1,η₀,hη₀,hη01,hη0r,C,hC,?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hμ hu U hU hspeed hs hsep hVC hVSlice hGC hDiv hV hG
    A B H c a Ω hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  obtain ⟨P,Bspace,hP,hPs,hDP,_hHP,hComp,_hBspace,_hPspace,hMatch⟩ :=
    TransportedCompactMatchingStreamC0.exists_compact_stream hT hr hrl ε μ μ₀
      hflow htransport h1 hc hμ hu hU hspeed hsep hVC hVSlice hGC hDiv
  have hmatch (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : x ∈ Metric.ball (centers μ i t) (3*r)) :
      perp (gradient (fun z => P (t,z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x :=
    (hMatch i t ht x (Metric.ball_subset_closedBall hx)).1
  have hcenter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      perp (gradient (fun z => P (t,z)) (centers μ i t)) =
        ClusterVarianceDynamics.exteriorField ε μ u t (centers μ i t) :=
    hmatch i t ht _ (Metric.mem_ball_self (by positivity))
  have hWPe := PrescribedExteriorTransport.aestronglyMeasurable_defectBound ε μ P
    (ClusterVarianceDynamics.exteriorField ε μ u) c a Ω hcenter hWm
  have hBudgetIPe := (PrescribedExteriorTransport.integrable_budget_iff_source ε μ P
    (ClusterVarianceDynamics.exteriorField ε μ u) c a Ω A B H hcenter).mpr hBudgetI
  have hBudgetPe : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0 := by
    rw [PrescribedExteriorTransport.integral_budget_eq_source ε μ P
      (ClusterVarianceDynamics.exteriorField ε μ u) c a Ω A B H hT.le hcenter]
    exact hBudget
  refine ⟨P,hP,hPs,hDP,hComp,hmatch,?_⟩
  exact hGrowth hη hηη hT ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
    hinit hpre htime hinit24 hμ hu hU hspeed hs hsep P hP hPs hDP hV hG hmatch
    A B H c a hΩ hAm hBm hHm hWPe hA0 hB0 hH0 hsup hDA hDB hDH hBudgetIPe hBudgetPe

end EulerLean.Patch.GivenExteriorPhysicalGrowthC1
