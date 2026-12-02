import EulerLean.Patch.NonnegativeLocalizedNeutralPairConcentration
import EulerLean.Patch.SourceRearrangedInitialData

/-!
# Actual rough-flow pair concentration from literal disk rearrangements

Source: Lemma3.3, PDF pp.25 and80--81. Literal initial pushforward equality
and AE measurability give true initial memberships, value bounds and mass.
The actual AE initial carrier constructs a compact indicator representative
internally. Genuine first/24th integrabilities precede transfers of the
actual centroid, variance, logarithmic deficit and centered moment.

ONLY the initial representative changes within its AE class. The current
densities, original arbitrary-velocity flow, maps, exterior field, initial
separation and literal strict-past budget remain unchanged. One R/delta0/
eta0/C precedes ALL data and arbitrary caller delta, on EVERY T>=0.
No initial Lp/top/value/mass/compact certificate, prescribed total-vorticity
path, original global field regularity, speed or Osgood oracle is supplied.
The initial numerical concentration assumptions remain genuine inputs.
This application is not yet a named Lemma3.3 semantic certification.
-/

noncomputable section
namespace EulerLean.Patch.RearrangedNeutralPairConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics SourceEssentialSupport
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) (hrl : r ≤ ellMinus / 32) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C ≥ 1,
      C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 ∧
      ∀ {η δ T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hδ : 0 < δ) (_hδδ : δ ≤ δ₀) (_hT : 0 ≤ T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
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
    (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (_hcheck : ∀ τ ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Ico (0 : ℝ) τ, ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) →
        (∀ t ∈ Icc (0 : ℝ) τ, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀) ∧
        (∫ t in 0..τ, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
          variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
          Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
          0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
          (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
          (∀ᵐ x ∂(volume : Measure Plane),
            x ∉ Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
          SourceEssentialSupport.essentialSupport (μ i t) ⊆
            Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
          C * SupportScale.polynomialRadius η (spre + t) < R / 2 ∧
          (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0)) ∧
        ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
        C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + NeutralPairSourceNorms.hessianNorm r (centers μ) V t)) := by
  obtain ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀, hη01, hη0R, C, hC, hUniform, hPrevious⟩ :=
    NonnegativeLocalizedNeutralPairConcentration.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀, hη01, hη0R, C, hC, hUniform, ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    hμ₀ hrearrangement hinit hinit24 hinitSupport hμ hinitSep V hfield S hS hV hdiv hTube hcheck
  classical
  choose ν hEq hCompact hSupport hLp hPos hHeight hMass hMapν hFirstμ hFirstν
    h24μ h24ν hCenter hVariance hDeficit hMoment using fun i =>
      SourceRearrangedInitialData.exists_compact_data hη (hμ₀ i) (hrearrangement i) (hinitSupport i)
  have hνtransport (i : Fin 2) : Flow.ExactTransportOn T (μ i) (ν i) X :=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (hEq i).symm).mp (htransport i)
  have hνinit (i : Fin 2) : variance (ν i) + deficit η (ν i) ≤ Cinit * η ^ 2 := by
    rw [hVariance i, hDeficit i]
    exact hinit i
  have hν24 (i : Fin 2) :
      (∫ x : Plane, ν i x * ‖x - (∫ y : Plane, ν i y • y)‖ ^ 24) ≤ Cinit * (η * (1 + spre)) ^ 8 := by
    rw [hMoment i]
    exact hinit24 i
  have hνsupport (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, ν i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → ν i x = 0 := by
    rw [hCenter i]
    filter_upwards [hEq i, hinitSupport i] with x he hs
    exact fun hn => he.trans (hs hn)
  exact hPrevious hη hηη hδ hδδ hT hpre htime μ ν hflow hνtransport
    (fun i => hLp i 1) (fun i => hLp i ⊤) hPos hHeight hMass hCompact
    hνinit hν24 hνsupport hμ hinitSep V hfield hS hV hdiv hTube hcheck

end EulerLean.Patch.RearrangedNeutralPairConcentration
