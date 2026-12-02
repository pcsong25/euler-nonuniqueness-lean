import EulerLean.Patch.LiteralNormFullConcentrationNonnegativeC1
import EulerLean.Patch.SourceInitialRearrangement

/-!
# C1 literal-norm concentration from a genuine essential initial carrier

Source PDF pp.24,35--36 and75--80. An any-entry original transported
initial density has an honest AE carrier, not necessarily pointwise
compact support. The explicit compact indicator representative has true
compact support and agrees AE with that SAME initial density. Initial
memberships, mass, centroid, variance/deficit,24th moment and exact
transport transfer through genuine AE equality before the certified C1
concentration theorem is applied.

The ORIGINAL current densities, original flow/inverse maps, actual
hardcoded exterior, literal coefficients/budget and preceding age remain
unchanged. Closed spatial data and genuine interior C1 suffice; no joint
time-infinity, disk-at-entry or initial pointwise-CS assertion is made.
This is the initial-representative adapter, not a producer of the actual
arc field bounds, budget, concentration bootstrap or transverse crossing.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EssentialInitialLiteralNormConcentrationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open MaterialStreamHessian
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 ≤ T)
        (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
        (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
        {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
        (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
        (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
        (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
        (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
        (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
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
  obtain ⟨η₀,hη₀,hη01,C,hC,hPrevious⟩ :=
    LiteralNormFullConcentrationNonnegativeC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨η₀,hη₀,hη01,C,hC,?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass
    hinit spre hpre htime hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep hVC D hD hSlice hGC hHC hDiv hReceive S hS hV hG hInterior E hE hBound Ω hΩ hsup hBudget
  classical
  let b₀ (i : ι) : Plane := ∫ y : Plane, μ₀ i y • y
  let K (i : ι) := Metric.closedBall (b₀ i) (Cinit * SupportScale.polynomialRadius η spre)
  let ν₀ (i : ι) : Plane → ℝ := SourceInitialRearrangement.compactRepresentative (K i) (μ₀ i)
  have hEq (i : ι) : ν₀ i =ᵐ[volume] μ₀ i :=
    SourceInitialRearrangement.compactRepresentative_ae_eq (hinitSupport i)
  have hCompact (i : ι) : HasCompactSupport (ν₀ i) :=
    SourceInitialRearrangement.hasCompactSupport_compactRepresentative (isCompact_closedBall _ _) (μ₀ i)
  have hCenter (i : ι) : (∫ y : Plane, ν₀ i y • y) = b₀ i :=
    integral_congr_ae ((hEq i).mono fun _ hx => by simp only [hx])
  have hν1 (i : ι) : MemLp (ν₀ i) 1 volume := (memLp_congr_ae (hEq i)).mpr (h1 i)
  have hνTop (i : ι) : MemLp (ν₀ i) ⊤ volume := (memLp_congr_ae (hEq i)).mpr (hTop i)
  have hνpos (i : ι) : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ ν₀ i x := by
    filter_upwards [hEq i, hpos i] with x hx hp
    rwa [hx]
  have hνheight (i : ι) : ∀ᵐ x ∂(volume : Measure Plane), ν₀ i x ≤ (Real.pi * η ^ 2)⁻¹ := by
    filter_upwards [hEq i, hheight i] with x hx hp
    rwa [hx]
  have hνmass (i : ι) : (∫ x : Plane, ν₀ i x) = 1 := (integral_congr_ae (hEq i)).trans (hmass i)
  have hνtransport (i : ι) : Flow.ExactTransportOn T (μ i) (ν₀ i) X :=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (hEq i).symm).mp (htransport i)
  have hνinit (i : ι) : variance (ν₀ i) + deficit η (ν₀ i) ≤ Cinit * η ^ 2 := by
    have hi := VarianceConcentration.variance_deficit_congr (hEq i) η
    rw [hi.1, hi.2]
    exact hinit i
  have hνinit24 (i : ι) :
      (∫ x : Plane, ν₀ i x * ‖x - (∫ y : Plane, ν₀ i y • y)‖ ^ 24) ≤
        Cinit * (η * (1 + spre)) ^ 8 := by
    rw [hCenter i]
    exact (integral_congr_ae ((hEq i).mono fun _ hx => by simp only [hx, b₀])).trans_le (hinit24 i)
  have hνsupport (i : ι) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, ν₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → ν₀ i x = 0 := by
    rw [hCenter i]
    filter_upwards [hEq i, hinitSupport i] with x he hs
    exact fun hn => he.trans (hs hn)
  exact hPrevious hη hηη hT ε μ ν₀ hε hεsum hflow hνtransport hν1 hνTop hνpos hνheight hνmass
    hCompact hνinit hpre htime hνinit24 hνsupport hμ hu hU hAo hCo hRange hspeed hmod
    hsep hVC hD hSlice hGC hHC hDiv hReceive hS hV hG hInterior hE hBound hΩ hsup hBudget

end EulerLean.Patch.EssentialInitialLiteralNormConcentrationC1
