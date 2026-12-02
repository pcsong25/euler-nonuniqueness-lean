import EulerLean.Patch.UnstoppedLocalizedNeutralPairConcentration
import EulerLean.Patch.ZeroTimeSourceEstimates

/-!
# Actual abstract neutral-pair concentration on every nonnegative interval

Source: Lemma 3.3, PDF page25. Positive time uses the actual maximal-good-
interval continuation for the original rough flow. At zero time, actual
initial transport, genuine weighted integrability and proved rearrangement
positivity give the initial estimates; a strict closed/open carrier margin
preserves actual OPEN essential support. No endpoint jet is postulated.

One enlarged C and uniformly smaller eta/delta thresholds precede ALL
physical data and arbitrary caller delta. No future support/separation,
original global field continuity/speed/Osgood or any PDE estimate is an
input. Initial norm/value/mass/compact certificates are explicit here;
the literal initial disk-rearrangement conversion is separate.
-/

noncomputable section
namespace EulerLean.Patch.NonnegativeLocalizedNeutralPairConcentration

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
  obtain ⟨R, hR, hRr, hRl, δp, hδp, hδp1, ηp, hηp, hηp1, hηpR, Cp, hCp, _, hPositive⟩ :=
    UnstoppedLocalizedNeutralPairConcentration.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  let C := 1 + Cp + Cinit
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hCp, hCinit]
  have hCpC : Cp ≤ C := by dsimp only [C]; linarith only [hCinit]
  have hCiC : Cinit < C := by dsimp only [C]; linarith only [hCp]
  have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
  obtain ⟨ηs, hηs, _, hSmall⟩ := SupportScale.exists_threshold (zero_le_one.trans hC1) (half_pos hR)
  let η₀ := min ηp ηs
  have hη₀ : 0 < η₀ := lt_min hηp hηs
  have hη01 : η₀ < 1 := (min_le_left _ _).trans_lt hηp1
  have hη0R : η₀ < R := (min_le_left _ _).trans_lt hηpR
  let δs := (ellMinus / 4) / (C * (ellPlus + 1))
  have hden : 0 < C * (ellPlus + 1) := mul_pos (zero_lt_one.trans_le hC1) (by linarith only [hPlus])
  have hδs : 0 < δs := div_pos (by positivity) hden
  let δ₀ := min δp δs
  have hδ₀ : 0 < δ₀ := lt_min hδp hδs
  have hsmallδ : C * (ellPlus + 1) * δ₀ ≤ ellMinus / 4 := by
    calc
      _ ≤ C * (ellPlus + 1) * δs := mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
      _ = ellMinus / 4 := mul_div_cancel₀ _ hden.ne'
  have hη0sq : η₀ ^ 2 ≤ 1 := by nlinarith only [hη₀.le, hη01.le]
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, (min_le_left _ _).trans hδp1,
    η₀, hη₀, hη01, hη0R, C, hC1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hη0sq]) (zero_le_one.trans hC1)) hδ₀.le).trans hsmallδ
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hinitSep V hfield S hS hV hdiv hTube hcheck
  have hηp' : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηs' : η < ηs := hηη.trans_le (min_le_right _ _)
  have hδp' : δ ≤ δp := hδδ.trans (min_le_left _ _)
  have hη1 : η ≤ 1 := hηp'.le.trans hηp1.le
  have hpoly (t : ℝ) (ht : 0 ≤ t) : 0 < SupportScale.polynomialRadius η (spre + t) := by
    unfold SupportScale.polynomialRadius
    exact mul_pos (Real.rpow_pos_of_pos hη _)
      (Real.rpow_pos_of_pos (by linarith only [hpre, ht]) _)
  have hpolysmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      C * SupportScale.polynomialRadius η (spre + t) < R / 2 :=
    hSmall η hη hηs' (spre + t) (by linarith only [hpre, ht.1]) (by linarith only [htime, ht.2])
  have hcap : C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 := by
    have hηsq : η ^ 2 ≤ 1 := by nlinarith only [hη.le, hη1]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hηsq]) (zero_le_one.trans hC1)) hδ.le).trans
        ((mul_le_mul_of_nonneg_left hδδ hden.le).trans hsmallδ)
  by_cases hTp : 0 < T
  · have hp := hPositive hη hηp' hδ hδp' hTp hpre htime μ μ₀ hflow htransport
      h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ
      hinitSep V hfield hS hV hdiv hTube hcheck
    constructor
    · intro t ht
      constructor
      · intro i
        have hh := (hp.1 t ht).1 i
        have hRadius : Cp * SupportScale.polynomialRadius η (spre + t) ≤
            C * SupportScale.polynomialRadius η (spre + t) :=
          mul_le_mul_of_nonneg_right hCpC (hpoly t ht.1).le
        refine ⟨hh.1, hh.2.1, hh.2.2.1.trans (mul_le_mul_of_nonneg_right hCpC (sq_nonneg η)),
          hh.2.2.2.1, hh.2.2.2.2.1,
          hh.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCpC (by positivity)), ?_,
          (hh.2.2.2.2.2.2.2.1).trans (Metric.ball_subset_ball hRadius), hpolysmall t ht,
          hh.2.2.2.2.2.2.2.2.2⟩
        filter_upwards [hh.2.2.2.2.2.2.1] with x hx
        exact fun hn => hx (fun hin => hn (Metric.ball_subset_ball hRadius hin))
      · obtain ⟨hg, _, hlo, hhi⟩ := (hp.1 t ht).2
        exact ⟨hg.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCpC (by positivity)) hδ.le), hcap, hlo, hhi⟩
    · filter_upwards [hp.2, ae_restrict_mem measurableSet_Ioo] with t hdt ht
      intro i
      refine ⟨(hdt i).1, (hdt i).2.trans ?_⟩
      have hH0 := (NeutralPairSourceNorms.norms_nonneg r (centers μ) V t).2.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpC (sq_nonneg η)) (by linarith only [hH0])
  · have hTzero : T = 0 := le_antisymm (le_of_not_gt hTp) hT
    subst T
    constructor
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      constructor
      · intro i
        have hsmall : C * SupportScale.polynomialRadius η spre < R / 2 := by
          simpa only [add_zero] using hpolysmall 0 ⟨le_rfl, le_rfl⟩
        simpa only [add_zero, centers] using ZeroTimeSourceEstimates.estimates_at_zero
          hη hpre hCinit hCiC hflow (htransport i) (h1 i) (hTop i)
          (hpos i) (hheight i) (hmass i) (hinit i) (hinit24 i) (hinitSupport i) hsmall
      · refine ⟨?_, hcap, ?_, ?_⟩
        · simp only [sub_self, norm_zero]
          positivity
        · linarith only [hinitSep.1, hMinus]
        · linarith only [hinitSep.2, hPlus]
    · simp

end EulerLean.Patch.NonnegativeLocalizedNeutralPairConcentration
