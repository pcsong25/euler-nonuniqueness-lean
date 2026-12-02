import EulerLean.Patch.GivenExteriorFullConcentrationC1
import EulerLean.Patch.LiteralSourceCoefficientDataC1

/-!
# Positive-time C1 concentration with the original literal source norms

Source PDF p.24. The SAME constants precede every scale, positive
physical interval, elapsed age and original transported family. The
exterior is original u minus the canonical WHOLE signed finite cluster.
Actual closed spatial data and interior velocity/Jacobian C1 produce the
literal open-UNION2r A/H and full independent frozen-i/receiving-j B.
A GENUINE L1 envelope for the original material rows gives literal B L1;
SAME-flow centroid/mean transport gives the exact mean-frame defect L1.
These certificates precede the actual complete source-budget integral.

No arbitrary coefficient, coefficient measurability, derivative cap,
budget-L1 certificate, Pe, future carrier, current moment/variance,
phase, time infinity or endpoint material jet is an input. The actual
numerical source bounds, initial density certificates, separation and
bounded continuous Osgood flow remain honest inputs. Spatial domains
need be open only in space. Material data concern ONLY interior time.
All physical concentration/support/moment/centroid-defect conclusions
are the unchanged given-history C1 result; zero time is a separate
adapter. This neither constructs a history nor proves the main theorem.
-/

noncomputable section
namespace EulerLean.Patch.LiteralNormFullConcentrationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open MaterialStreamHessian
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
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
        (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
            (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
        (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
        {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
        (_hRange : 1 + 2*U*T ≤ Ao)
        (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
        (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x-y‖ ≤ Ao →
          ‖u t x-u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x-y‖)
        (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
        (_hVC : ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          (Icc (0 : ℝ) T ×ˢ univ))
        {D : ℝ → Set Plane} (_hD : ∀ t ∈ Icc (0 : ℝ) T, IsOpen (D t))
        (_hSlice : ∀ t ∈ Icc (0 : ℝ) T,
          ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t) (D t))
        (_hGC : ContinuousOn (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ D p.1})
        (_hHC : ContinuousOn (spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ D p.1})
        (_hDiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ D t,
          LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0)
        (_hReceive : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
          x ∈ Metric.ball (centers μ i t) (4*r) → x ∈ D t)
        {S : Set (ℝ × Plane)} (_hS : IsOpen S)
        (_hV : ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) S)
        (_hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))) S)
        (_hInterior : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i x,
          x ∈ Metric.ball (centers μ i t) (3*r) → (t,x) ∈ S)
        {E : ℝ → ℝ} (_hE : Integrable E ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i j x,
          x ∈ Metric.closedBall (centers μ j t) (2*r) →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
              (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t,x)‖ ≤ E t)
        {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hsup : ∀ t ∈ Icc (0 : ℝ) T,
          SourceExteriorNormIdentification.spatialNorm (2*r) (centers μ)
            (ClusterVarianceDynamics.exteriorField ε μ u) t + |Ω t| ≤ C0)
        (_hBudget : (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ
          (ClusterVarianceDynamics.exteriorField ε μ u) Ω t) ≤ C0),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
        variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
        C * SupportScale.polynomialRadius η (spre + t) ≤
          C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) ∧
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) (ClusterVarianceDynamics.exteriorField ε μ u) t i‖ ≤
          C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2*r) (centers μ)
            (ClusterVarianceDynamics.exteriorField ε μ u) t)) := by
  obtain ⟨η₀,hη₀,hη01,C,hC,hFull⟩ :=
    GivenExteriorFullConcentrationC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨η₀,hη₀,hη01,C,hC,?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep hVC D hD hSlice hGC hHC hDiv hReceive S hS hV hG hInterior E hE hBound Ω hΩ hsup hBudget
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsep' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : ι) (hji : j ≠ i) :=
    hsep t ht i j hji.symm
  have hSpatial (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : x ∈ Metric.closedBall (centers μ i t) (2*r)) : x ∈ D t := by
    apply hReceive t ht i x
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  have hMaterial (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (j : ι) (x : Plane)
      (hx : x ∈ Metric.closedBall (centers μ j t) (2*r)) : (t,x) ∈ S := by
    apply hInterior t ht j x
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨hAm,hBm,hHm,hA0,hB0,hH0,hDA,hDB,hDH,hBudgetI⟩ :=
    LiteralSourceCoefficientDataC1.coefficient_certificates hr hT hell ε hflow htransport h1 hc hμ huAE
      hU hspeed hsep' hVC hD hSlice hGC hHC hSpatial hS hG hMaterial hE hBound hΩ
  have hVC4 (i : ι) := hVC.mono (show
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)} ⊆
        Icc (0 : ℝ) T ×ˢ (univ : Set Plane) from fun p hp => ⟨hp.1,mem_univ _⟩)
  have hSlice4 (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    (hSlice t ht).mono (hReceive t ht i)
  have hGC4 (i : ι) := hGC.mono (show
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)} ⊆
        {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ D p.1} from
      fun p hp => ⟨hp.1,hReceive p.1 hp.1 i p.2 hp.2⟩)
  have hDiv4 (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : x ∈ Metric.ball (centers μ i t) (4*r)) := hDiv t ht x (hReceive t ht i x hx)
  have hV3 (i : ι) := hV.mono (show
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)} ⊆ S from
      fun p hp => hInterior p.1 hp.1 i p.2 hp.2)
  have hG3 (i : ι) := hG.mono (show
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)} ⊆ S from
      fun p hp => hInterior p.1 hp.1 i p.2 hp.2)
  exact hFull hη hηη hT ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
    hinit hpre htime hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hsep
    hVC4 hSlice4 hGC4 hDiv4 hV3 hG3
    (SourceExteriorNormIdentification.spatialNorm (2*r) (centers μ) (ClusterVarianceDynamics.exteriorField ε μ u))
    (SourceExteriorNormIdentification.materialNorm (2*r) ε (centers μ) (ClusterVarianceDynamics.exteriorField ε μ u))
    (SourceExteriorNormIdentification.hessianNorm (2*r) (centers μ) (ClusterVarianceDynamics.exteriorField ε μ u))
    hΩ hAm hBm hHm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget

end EulerLean.Patch.LiteralNormFullConcentrationC1
