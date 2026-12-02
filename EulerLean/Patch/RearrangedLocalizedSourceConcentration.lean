import EulerLean.Patch.NonnegativeLocalizedSourceConcentration
import EulerLean.Patch.SourceRearrangedInitialData

/-!
# Abstract source concentration from literal initial disk rearrangements

Source: Lemma3.2, PDF page24. Literal initial pushforward equality and
AE measurability derive all initial memberships, positivity, height and
unit mass. The initial AE closed carrier constructs a compact indicator
representative. Genuine first and physical24 integrability precede all
centroid, variance, logarithmic-deficit and moment transfers.

ONLY the initial representative changes within its AE class. The SAME
current densities, original arbitrary velocity and regular flow, exterior,
rotation, actual mean derivative and extended budget remain unchanged.
Constants precede every density, phase, interval and preceding time.
No original global velocity regularity, future carrier, current norm or
hard PDE conclusion is assumed. Source initial numerical estimates and
whole-interval separation remain explicit legitimate hypotheses.
-/

noncomputable section
namespace EulerLean.Patch.RearrangedLocalizedSourceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R = r / 4 ∧ R < r / 2 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 ≤ T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_hμ₀ : ∀ i, AEMeasurable (μ₀ i) volume)
    (_hrearrangement : ∀ i, Measure.map (μ₀ i) volume = Measure.map (DiskDensity.density η) volume)
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      Cinit * (η * (1 + spre)) ^ 8)
    (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hbudget : ExtendedSourceRotationBudget.total T r ε μ V Ω ≤ ENNReal.ofReal C0),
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
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < R / 2 ∧
        SourceEssentialSupport.essentialSupport (μ i t) ⊆
          Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
        C * SupportScale.polynomialRadius η (spre + t) < R / 2 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V t)) := by
  obtain ⟨R, hR, hReq, hRr, η₀, hη₀, hη01, C, hC, hPrevious⟩ :=
    NonnegativeLocalizedSourceConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨R, hR, hReq, hRr, η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    hμ₀ hrearrangement hinit hinit24 hinitSupport hμ hsep V hfield
    S hS hV hdiv hTube Ω hΩ hbudget
  classical
  choose ν hEq hCompact hSupport hLp hPos hHeight hMass hMapν hFirstμ hFirstν
    h24μ h24ν hCenter hVariance hDeficit hMoment using fun i =>
      SourceRearrangedInitialData.exists_compact_data hη (hμ₀ i) (hrearrangement i) (hinitSupport i)
  have hνtransport (i : ι) : Flow.ExactTransportOn T (μ i) (ν i) X :=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (hEq i).symm).mp (htransport i)
  have hνinit (i : ι) : variance (ν i) + deficit η (ν i) ≤ Cinit * η ^ 2 := by
    rw [hVariance i, hDeficit i]
    exact hinit i
  have hν24 (i : ι) :
      (∫ x : Plane, ν i x * ‖x - (∫ y : Plane, ν i y • y)‖ ^ 24) ≤ Cinit * (η * (1 + spre)) ^ 8 := by
    rw [hMoment i]
    exact hinit24 i
  have hνsupport (i : ι) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, ν i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → ν i x = 0 := by
    rw [hCenter i]
    filter_upwards [hEq i, hinitSupport i] with x he hs
    exact fun hn => he.trans (hs hn)
  exact hPrevious hη hηη hT hpre htime ε μ ν hε hεsum hflow hνtransport
    (fun i => hLp i 1) (fun i => hLp i ⊤) hPos hHeight hMass hCompact
    hνinit hν24 hνsupport hμ hsep V hfield hS hV hdiv hTube hΩ hbudget

end EulerLean.Patch.RearrangedLocalizedSourceConcentration
