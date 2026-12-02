import EulerLean.Patch.OpenBallSourceConcentration
import EulerLean.Patch.SourceInitialRearrangement

/-!
# Source concentration from a genuinely essential initial carrier

Source: Lemma 3.2, PDF page 24. Initial representatives can have arbitrary
values on null sets. The actual essential initial ball supplies an explicit
compactly supported indicator representative; it does not imply pointwise
compact support of the original function. All initial norms, masses,
centroids, variance/deficit, physical24 bounds and exact transport transfer
by genuine almost-everywhere equality. The current densities, canonical
field, original physical flow, literal norms and rotation budget remain
the SAME functions. Uniform constants are unchanged.

No pointwise compact-support premise remains. Initial Lp, positivity,
height and mass certificates are explicit here; the literal source
rearrangement bridge is a separate proved input conversion.
-/

noncomputable section
namespace EulerLean.Patch.EssentialInitialSourceConcentration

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
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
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
    OpenBallSourceConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  refine ⟨η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ ω hω1 hω3 hωc1 hωc3 hωTop hωM
    hε hεsum X Y hflow htransport h1 hTop hpos hheight hmass hinit hinit24 hinitSupport hμ
    hsep V hfield S hS hV hdiv hTube Ω hΩ hbudget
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
  exact hPrevious hη hηη hT hpre htime ε μ ν₀ ω hω1 hω3 hωc1 hωc3 hωTop hωM
    hε hεsum hflow hνtransport hν1 hνTop hνpos hνheight hνmass hCompact hνinit hνinit24 hνsupport hμ
    hsep V hfield hS hV hdiv hTube hΩ hbudget

end EulerLean.Patch.EssentialInitialSourceConcentration
