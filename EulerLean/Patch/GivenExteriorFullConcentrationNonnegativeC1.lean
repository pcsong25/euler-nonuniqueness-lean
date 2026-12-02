import EulerLean.Patch.GivenExteriorFullConcentrationC1

/-!
# Full actual C1 source concentration including the zero-length interval

Source PDF p.24, Lemma3.2 allows every nonnegative physical duration.
ONE enlarged constant and ONE smaller threshold precede all scales,
intervals, initial densities and histories. Positive duration invokes
ONLY the actual field-only C1 concentration producer. At duration zero,
the SAME original RLF initial identity and exact transport prove actual
AE equality with the supplied initial density and its actual centroid.

Genuine initial physical24 weighted integrability and positivity and
the actual rearrangement deficit sign precede transfer of the initial
numerical estimates and centered carrier. The AE centroid assertion is
vacuous only on the genuinely empty open interval. No material endpoint
jet, current moment/cap, phase, Pe or future carrier is supplied.
The actual exterior remains u minus the canonical WHOLE modeled cluster,
the source frame remains the true mean and its derivative, material B
keeps independent frozen/receiving indices ONLY on Ioo, and no joint time
infinity is required. This estimates a given family, not its construction.
-/

noncomputable section
namespace EulerLean.Patch.GivenExteriorFullConcentrationNonnegativeC1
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
        (A B H : ℝ → ℝ) {Ω : ℝ → ℝ}
        (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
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
          (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
          (fun t => (PrescribedExteriorTransport.sourceDefect ε μ (ClusterVarianceDynamics.exteriorField ε μ u) (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0),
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
          C * η ^ 2 * (1 + H t)) := by
  obtain ⟨ηp, hηp, hηp1, Cp, hCp, hPositive⟩ :=
    GivenExteriorFullConcentrationC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  let C := 1 + Cp + Cinit
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hCp, hCinit]
  have hCCp : Cp ≤ C := by dsimp only [C]; linarith only [hCinit]
  have hCCinit : Cinit ≤ C := by dsimp only [C]; linarith only [hCp]
  obtain ⟨δ, hδ, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const hr)
  let η₀ := min ηp (δ / 2)
  refine ⟨η₀, lt_min hηp (half_pos hδ), (min_le_left _ _).trans_lt hηp1, C, hC1, ?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep hVC hVSlice hGC hDiv hV hG A B H Ω hΩ hAm hBm hHm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hηp' : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηδ : η < δ := (hηη.trans_le (min_le_right _ _)).trans (half_lt_self hδ)
  have hη1 : η ≤ 1 := hηp'.le.trans hηp1.le
  have hcap : C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r := hSmall ⟨hη, hηδ⟩
  have hpoly (t : ℝ) (ht : 0 ≤ t) : 0 ≤ SupportScale.polynomialRadius η (spre + t) := by
    unfold SupportScale.polynomialRadius
    exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith only [hpre, ht]) _)
  have hpolyBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      C * SupportScale.polynomialRadius η (spre + t) ≤
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (SupportScale.polynomialRadius_le hη hη1 (by linarith only [hpre, ht.1])
        (by linarith only [htime, ht.2])) (zero_le_one.trans hC1)).trans_eq (by ring)
  by_cases hTp : 0 < T
  · have hresult := hPositive hη hηp' hTp ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
      hinit hpre htime hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod hsep
      hVC hVSlice hGC hDiv hV hG A B H hΩ hAm hBm hHm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
    constructor
    · intro t ht i
      have hh := hresult.1 t ht i
      refine ⟨hh.1, hh.2.1, hh.2.2.1.trans (mul_le_mul_of_nonneg_right hCCp (sq_nonneg η)),
        hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1.trans
          (mul_le_mul_of_nonneg_right hCCp (by positivity)), ?_, hpolyBound t ht, hcap⟩
      filter_upwards [hh.2.2.2.2.2.2.1] with x hx
      exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hCCp (hpoly t ht.1)) hin))
    · filter_upwards [hresult.2, ae_restrict_mem measurableSet_Ioo] with t hdt ht
      intro i
      refine ⟨(hdt i).1, (hdt i).2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp (sq_nonneg η))
        (by linarith only [hH0 t (Ioo_subset_Icc_self ht)])
  · have hTzero : T = 0 := le_antisymm (le_of_not_gt hTp) hT
    subst T
    have hzero (i : ι) : μ i 0 =ᵐ[volume] μ₀ i := by
      filter_upwards [hflow.trajectories, htransport i 0 ⟨le_rfl, le_rfl⟩] with x hx hh
      simpa only [hx.2.1] using hh
    have hcenter (i : ι) : centers μ i 0 = ∫ y : Plane, μ₀ i y • y :=
      IntervalCentroidTransport.centroid_initial (le_refl (0 : ℝ)) hflow (htransport i)
    constructor
    · intro t ht i
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      have hID := VarianceConcentration.variance_deficit_congr (hzero i) η
      have hcurrentPos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i 0 x := by
        filter_upwards [hzero i, hpos i] with x hx hp
        rwa [hx]
      have hI0 : 0 ≤ variance (μ i 0) :=
        integral_nonneg_of_ae (hcurrentPos.mono fun x hx => mul_nonneg hx (sq_nonneg _))
      have hsBall : ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.ball (∫ y : Plane, μ₀ i y • y)
            (Cinit * SupportScale.polynomialRadius η spre + 1) → μ₀ i x = 0 := by
        filter_upwards [hinitSupport i] with x hx
        exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
          ((Metric.mem_closedBall.mp hin).trans_lt (lt_add_one _))))
      have hD0initial : 0 ≤ deficit η (μ₀ i) := BallRearrangement.deficit_nonneg hη
        (h1 i) (hpos i) (hheight i) (hmass i) (LogarithmicTaylor.ae_support_origin hsBall)
      have hD0 : 0 ≤ deficit η (μ i 0) := by rw [hID.2]; exact hD0initial
      have hIDbound : variance (μ i 0) + deficit η (μ i 0) ≤ C * η ^ 2 := by
        rw [hID.1, hID.2]
        exact (hinit i).trans (mul_le_mul_of_nonneg_right hCCinit (sq_nonneg η))
      have hiInitial : Integrable
          (fun x : Plane => μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) volume :=
        CenteredDensityEstimate.integrable_weighted (hTop i) (hinitSupport i)
          (((continuous_id.sub continuous_const).norm.pow 24).continuousOn)
      have h24eq : (fun x : Plane => μ i 0 x * ‖x - centers μ i 0‖ ^ 24) =ᵐ[volume]
          (fun x => μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) :=
        (hzero i).mono fun x hx => by dsimp only; rw [hx, hcenter i]
      have h24 : (∫ x : Plane, μ i 0 x * ‖x - centers μ i 0‖ ^ 24) =
          ∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24 := integral_congr_ae h24eq
      have h24bound : (∫ x : Plane, μ i 0 x * ‖x - centers μ i 0‖ ^ 24) ≤
          C * (η * (1 + spre + 0)) ^ 8 := by
        rw [h24]
        simpa only [add_zero] using (hinit24 i).trans
          (mul_le_mul_of_nonneg_right hCCinit (by positivity))
      refine ⟨hI0, hD0, hIDbound, hiInitial.congr h24eq.symm,
        integral_nonneg_of_ae (hcurrentPos.mono fun x hx => mul_nonneg hx (by positivity)),
        h24bound, ?_, hpolyBound 0 ⟨le_rfl, le_rfl⟩, hcap⟩
      filter_upwards [hzero i, hinitSupport i] with x hx hs
      intro hn
      rw [hx]
      apply hs
      intro hin
      apply hn
      rw [hcenter i, add_zero]
      exact Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hCCinit (by simpa only [add_zero] using hpoly 0 le_rfl)) hin
    · simp


end EulerLean.Patch.GivenExteriorFullConcentrationNonnegativeC1
