import EulerLean.Patch.NonnegativeNeutralPairFullConcentration
import EulerLean.Patch.SourceRearrangedInitialData
import EulerLean.Euler.IntervalCanonicalFieldRegularity

/-!
# Actual canonical neutral-pair concentration from disk rearrangement

Source: Lemma3.3 and Section7.2, PDF pp.25 and 80--81. The initial
probability class is literally equimeasurable with the normalized disk.
The actual initial essential carrier constructs a compact indicator
representative internally, with true first/24th weighted integrability
before moment values transfer. No initial Lp, positivity, height, mass
or pointwise compact-support certificates are supplied.

Strong L1/L3 classes and uniform genuine finite L1/L-infinity vorticity
bounds derive the ACTUAL canonical field's joint continuity, speed and
Osgood modulus. These are qualitative inputs only: the concentration
constants precede ALL vorticity paths and their finite bounds. The SAME
current densities, canonical vorticity, maps, exterior field, initial
separation and literal strict-past source budget are retained. All T>=0
conclusions come from the proved nonnegative-time pair theorem.

No flow existence, weak Euler equation or broader abstract named
Lemma3.3 certification is asserted by this canonical application.
-/

noncomputable section
namespace EulerLean.Patch.CanonicalRearrangedNeutralPairConcentration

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
    (ω : ℝ → Plane → ℝ)
    (hω1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (hω3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hωc1 : Continuous (fun t : Icc (0 : ℝ) T => (hω1 t t.property).toLp (ω t)))
    (hωc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (hω3 t t.property).toLp (ω t)))
    (hωTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hωM : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)
    {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (ω t)) X Y)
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
      canonicalVelocity (ω t) x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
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
        HasDerivAt (centers μ i) (centroidRate (μ i) (fun s => canonicalVelocity (ω s)) t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + NeutralPairSourceNorms.hessianNorm r (centers μ) V t)) := by
  obtain ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀, hη01, hη0R, C, hC, hUniform, hPrevious⟩ :=
    NonnegativeNeutralPairFullConcentration.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀, hη01, hη0R, C, hC, hUniform, ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ ω hω1 hω3 hωc1 hωc3 hωTop hωM
    X Y hflow htransport hμ₀ hrearrangement hinit hinit24 hinitSupport hμ hinitSep
    V hfield S hS hV hdiv hTube hcheck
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
  obtain ⟨M, hM⟩ := hωM
  obtain ⟨hu, U, hU, Ao, hAo, Co, hCo, hRange, hspeed, hmod⟩ :=
    IntervalCanonicalFieldRegularity.source_field_inputs hT hω1 hω3 hωc1 hωc3 hωTop hM
  exact hPrevious hη hηη hδ hδδ hT hpre htime μ ν hflow hνtransport
    (fun i => hLp i 1) (fun i => hLp i ⊤) hPos hHeight hMass hCompact
    hνinit hν24 hνsupport hμ hu hU hAo hCo hRange.le hspeed hmod
    hinitSep V hfield hS hV hdiv hTube hcheck

end EulerLean.Patch.CanonicalRearrangedNeutralPairConcentration
