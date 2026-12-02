import EulerLean.Patch.SourceFullConcentration

/-!
# Actual source concentration on every nonnegative interval

Source: Lemma 3.2, PDF page 24, including its allowed zero-length interval.
One enlarged constant and one smaller threshold precede ALL transported
data and interval lengths. Positive intervals use the proved quantitative
package. At zero length the original RLF initial identity and exact
transport give the actual density equality with the initial datum. Genuine
weighted integrability and general rearrangement yield the required
moment and deficit signs before the legitimate initial bounds transfer.
The AE differential assertion is vacuous on the empty open interval.

Supplied source coefficients and qualitative bounded continuous Osgood
flow inputs remain explicit. No future concentration or support is input.
Literal-norm packaging and the final named manuscript contract are separate.
-/

noncomputable section
namespace EulerLean.Patch.SourceFullConcentrationNonnegative

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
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
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
    (_hRange : 1 + 2 * U * T ≤ Ao)
    (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
      ‖u t x - u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x - y‖)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (A B H : ℝ → ℝ) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) r →
      ‖fderiv ℝ (V t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i) (t, x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < r →
      ‖MaterialStreamHessian.spatialHessian (Function.uncurry V) (t, x)‖ ≤ H t)
    (_hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ)) Ω t) ≤ C0),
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
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + H t)) := by
  obtain ⟨ηp, hηp, hηp1, Cp, hCp, hPositive⟩ :=
    SourceFullConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  let C := 1 + Cp + Cinit
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hCp, hCinit]
  have hCCp : Cp ≤ C := by dsimp only [C]; linarith only [hCinit]
  have hCCinit : Cinit ≤ C := by dsimp only [C]; linarith only [hCp]
  obtain ⟨δ, hδ, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const hr)
  let η₀ := min ηp (δ / 2)
  refine ⟨η₀, lt_min hηp (half_pos hδ), (min_le_left _ _).trans_lt hηp1, C, hC1, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hsep V hfield S hS hV hdiv hTube A B H Ω hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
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
  · have hresult := hPositive hη hηp' hTp hpre htime ε μ μ₀ hε hεsum hflow htransport
      h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod
      hsep V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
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

end EulerLean.Patch.SourceFullConcentrationNonnegative
