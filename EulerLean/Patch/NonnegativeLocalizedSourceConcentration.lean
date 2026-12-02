import EulerLean.Patch.UnstoppedLocalizedSourceConcentration
import EulerLean.Patch.ZeroTimeSourceEstimates

/-!
# Actual abstract source concentration on every nonnegative interval

Source: Lemma3.2, PDF page24. The positive-time maximal-carrier proof
uses the ORIGINAL rough regular flow and the genuine finite extended
rotation budget. At zero time, actual initial transport and genuine
weighted integrability transfer the initial concentration estimates;
proved rearrangement gives the logarithmic-deficit sign. A strict
closed/open margin preserves TRUE essential support. No endpoint jet
is asserted. One enlarged constant and smaller threshold precede all
data, initial times and interval lengths. Literal initial rearrangement
and the named source statement are separate packaging steps.
-/

noncomputable section
namespace EulerLean.Patch.NonnegativeLocalizedSourceConcentration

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
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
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
  obtain ⟨R, hR, hReq, hRr, ηp, hηp, hηp1, Cp, hCp, hPositive⟩ :=
    UnstoppedLocalizedSourceConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  let C := 1 + Cp + Cinit
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCp, hCinit]
  have hCpC : Cp ≤ C := by dsimp only [C]; linarith only [hCinit]
  have hCiC : Cinit < C := by dsimp only [C]; linarith only [hCp]
  obtain ⟨δ, hδ, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const (half_pos hR))
  let η₀ := min ηp (δ / 2)
  have hη₀ : 0 < η₀ := lt_min hηp (half_pos hδ)
  have hη01 : η₀ < 1 := (min_le_left _ _).trans_lt hηp1
  refine ⟨R, hR, hReq, hRr, η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hsep V hfield
    S hS hV hdiv hTube Ω hΩ hbudget
  have hηp' : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηδ : η < δ := hηη.trans ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hη1 : η ≤ 1 := hηp'.le.trans hηp1.le
  have hOuter : C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < R / 2 :=
    hSmall ⟨hη, hηδ⟩
  have hPoly (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      C * SupportScale.polynomialRadius η (spre + t) ≤
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (SupportScale.polynomialRadius_le hη hη1 (by linarith only [hpre, ht.1])
        (by linarith only [htime, ht.2])) (zero_le_one.trans hC)
  have hPolyPos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 < SupportScale.polynomialRadius η (spre + t) := by
    unfold SupportScale.polynomialRadius
    exact mul_pos (Real.rpow_pos_of_pos hη _)
      (Real.rpow_pos_of_pos (by linarith only [hpre, ht.1]) _)
  by_cases hTp : 0 < T
  · have hp := hPositive hη hηp' hTp hpre htime ε μ μ₀ hε hεsum hflow htransport
      h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hsep V hfield
      hS hV hdiv hTube hΩ hbudget
    constructor
    · intro t ht i
      obtain ⟨hI, hD, hID, hi24, hM0, hM24, hs, _, _, hEss, _, hHalf⟩ := hp.1 t ht i
      have hRadius : Cp * SupportScale.polynomialRadius η (spre + t) ≤
          C * SupportScale.polynomialRadius η (spre + t) :=
        mul_le_mul_of_nonneg_right hCpC (hPolyPos t ht).le
      refine ⟨hI, hD, hID.trans (mul_le_mul_of_nonneg_right hCpC (sq_nonneg η)), hi24, hM0,
        hM24.trans (mul_le_mul_of_nonneg_right hCpC (by positivity)), ?_, hPoly t ht,
        hOuter, hEss.trans (Metric.ball_subset_ball hRadius), (hPoly t ht).trans_lt hOuter, hHalf⟩
      filter_upwards [hs] with x hx
      exact fun hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall hRadius hin))
    · filter_upwards [hp.2, ae_restrict_mem measurableSet_Ioo] with t hdt ht
      intro i
      refine ⟨(hdt i).1, (hdt i).2.trans ?_⟩
      have hn := (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).2.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpC (sq_nonneg η))
        (by linarith only [hn])
  · have hTzero : T = 0 := le_antisymm (le_of_not_gt hTp) hT
    subst T
    constructor
    · intro t ht i
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      have hSmall0 : C * SupportScale.polynomialRadius η spre < R / 2 := by
        simpa only [add_zero] using (hPoly 0 ⟨le_rfl, le_rfl⟩).trans_lt hOuter
      obtain ⟨hI, hD, hID, hi24, hM0, hM24, hs, hEss, hSmallR, hHalf⟩ :=
        ZeroTimeSourceEstimates.estimates_at_zero hη hpre hCinit hCiC hflow (htransport i)
          (h1 i) (hTop i) (hpos i) (hheight i) (hmass i) (hinit i) (hinit24 i)
          (hinitSupport i) hSmall0
      have hClosed : ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i 0) (C * SupportScale.polynomialRadius η spre) →
            μ i 0 x = 0 := by
        filter_upwards [hs] with x hx
        exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))
      simpa only [add_zero, centers] using
        And.intro hI (And.intro hD (And.intro hID (And.intro hi24 (And.intro hM0
          (And.intro hM24 (And.intro hClosed (And.intro (hPoly 0 ⟨le_rfl, le_rfl⟩)
            (And.intro hOuter (And.intro hEss (And.intro hSmallR hHalf))))))))))
    · simp

end EulerLean.Patch.NonnegativeLocalizedSourceConcentration
