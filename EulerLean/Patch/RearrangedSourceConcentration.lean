import EulerLean.Patch.EssentialInitialSourceConcentration

/-!
# Canonical source concentration from literal disk rearrangement

Source: the initial rearrangement hypotheses and numerical conclusions of
Lemma 3.2, PDF page 24. The equality of pushforward Lebesgue measures is
literal equimeasurability with the actual normalized open disk. Primary
mathlib IdentDistrib and the proved disk formulas derive all Lp membership,
nonnegativity, height and unit mass. The actual essential initial carrier
supplies its compact representative internally. No supplied Lp, height,
mass, compact-representative or qualitative field certificate is needed.

The same quantitative constants precede ALL canonical bounded-vorticity
paths and their finite norm bound. This is the canonical application;
the displayed abstract source lemma's broader exterior-drift flow scope
requires a separate localization/interpretation argument. No full named
Lemma 3.2 certification is claimed here.
-/

noncomputable section
namespace EulerLean.Patch.RearrangedSourceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 ≤ T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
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
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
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
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      canonicalVelocity (ω t) x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hbudget : SourceRotationBudget.total T r ε μ V Ω ≤ C0),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
        variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
        C * SupportScale.polynomialRadius η (spre + t) ≤
          C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) ∧
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r ∧
        Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ⊆
          Metric.ball (centers μ i t) (C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ)) ∧
        Metric.ball (centers μ i t) (C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ)) ⊆
          Metric.ball (centers μ i t) r) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) (fun s => canonicalVelocity (ω s)) t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V t)) := by
  obtain ⟨η₀, hη₀, hη01, C, hC, hPrevious⟩ :=
    EssentialInitialSourceConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ ω hω1 hω3 hωc1 hωc3 hωTop hωM
    hε hεsum X Y hflow htransport hμ₀ hrearrangement hinit hinit24 hinitSupport hμ
    hsep V hfield S hS hV hdiv hTube Ω hΩ hbudget
  have hp (i : ι) := SourceInitialRearrangement.initial_properties hη (hμ₀ i) (hrearrangement i)
  exact hPrevious hη hηη hT hpre htime ε μ μ₀ ω hω1 hω3 hωc1 hωc3 hωTop hωM
    hε hεsum hflow htransport (fun i => (hp i).1 1) (fun i => (hp i).1 ⊤)
    (fun i => (hp i).2.1) (fun i => (hp i).2.2.1) (fun i => (hp i).2.2.2)
    hinit hinit24 hinitSupport hμ hsep V hfield hS hV hdiv hTube hΩ hbudget

end EulerLean.Patch.RearrangedSourceConcentration
