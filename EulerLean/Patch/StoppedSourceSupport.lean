import EulerLean.Patch.SourceGivenExteriorSupportRate
import EulerLean.Patch.IntervalSourceLabelRegularity
import EulerLean.Patch.SourceAdaptedRadiusComparability
import EulerLean.Patch.SourceSupportCost
import EulerLean.Patch.SupportBarrierSupersolution
import EulerLean.Patch.ClippedCharacteristicComparison
import EulerLean.Patch.SourceBarrierPreparation

/-!
# Actual source support improvement on the original stopped interval

Source: the comparison following (7.9), PDF page 80. Constants are fixed
before every transported datum, phase and interval. The genuine given-field
radius rate derives its variance and moment inputs. Actual positive-time
continuous representatives and essential initial labels supply the true
clipped-characteristic jets and geometry. The real source coefficient
budget constructs an actual AC supersolution, and scalar comparison
proves the polynomial support bound and strict half-radius improvement.

No moment, variance, support-rate, radius-comparison, label-regularity,
cost-integral or supersolution conclusion is assumed. The provisional
stopped support is still a hypothesis here; its removal is a separate
first-contact argument. Globally continuous bounded Osgood velocity
properties are explicit qualitative bounded-flow inputs.
-/

noncomputable section
namespace EulerLean.Patch.StoppedSourceSupport

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate
  SourceEssentialSupport ClippedScalarRadius
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ 1 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C > 0,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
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
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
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
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0) ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) := by
  obtain ⟨Rg, hRg, hRgr, hRg1, Rrate, hRgRate, hRr, hRell, ηg, hηg, hηg1, Cr, hCr, hRate⟩ :=
    SourceGivenExteriorSupportRate.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨Rc, hRc, hRcr, hRcell, hCompare⟩ :=
    SourceAdaptedRadiusComparability.exists_radius (ι := ι) hr hell hrl hC0
  let e := Real.exp 1
  let R := min Rg (min Rc (1 / (2 * e)))
  let Cb := SourceBarrierPreparation.coefficient Cinit
  let M := (1 + C0) ^ 2 + C0
  have he : 0 < e := Real.exp_pos _
  have hR : 0 < R := lt_min hRg (lt_min hRc (by dsimp only [e]; positivity))
  have hRRg : R ≤ Rg := min_le_left _ _
  have hRRc : R ≤ Rc := (min_le_right _ _).trans (min_le_left _ _)
  have hRsmall : R ≤ 1 / (2 * e) := (min_le_right _ _).trans (min_le_right _ _)
  have hRr : R < r := (hRRg.trans hRgr).trans_lt (by linarith)
  have hCb : 1 ≤ Cb := (SourceBarrierPreparation.coefficient_bounds hCinit).1
  have hCbpos : 0 < Cb := zero_lt_one.trans_le hCb
  obtain ⟨ηb, hηb, hηb1, hBarrier⟩ := SupportBarrierSupersolution.exists_threshold
    (M := M) hCr.le hCb (show 0 < R / (2 * e) by positivity)
  let η₀ := min ηg ηb
  let C := e * Cb * Real.exp ((1 + Cr) * M)
  refine ⟨R, hR, hRRg.trans hRgr, hRRg.trans hRg1, η₀, lt_min hηg hηb,
    (min_le_left _ _).trans_lt hηg1, C, by dsimp only [C]; positivity, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hs hsep V hfield S hS hV hdiv hTube A B H Ω hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hηg' : η < ηg := hηη.trans_le (min_le_left _ _)
  have hηb' : η < ηb := hηη.trans_le (min_le_right _ _)
  have hη1 : η ≤ 1 := hηg'.le.trans hηg1.le
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Rg → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRRg hin))
  obtain ⟨P, hP, G, hG, hGS, hTubeG, hstream, hRateAE⟩ := hRate hη hηg' hT hpre htime ε μ μ₀ hε hεsum
    hflow htransport h1 hTop hpos hheight hmass hc hinit hinit24 hμ huAE hU hspeed hsG hsep
    V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hLabels := IntervalSourceLabelRegularity.label_regularity hT hell hrl hRr hU hAo hCo hRange
    hflow htransport h1 hpos hmass hc hμ hu hspeed hmod hs hsep hΩ ε hP
  let Z := IntervalContinuousFlow.forward T u
  let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
  let k := SourceSupportCost.cost η ε μ V A B H Ω
  let rb := SupportComparisonBarrier.radius Cb (1 + Cr) η spre k H
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, centers μ i t) ∈ S :=
    hTube t ht i _ (Metric.mem_closedBall_self (by linarith))
  have hk := SourceSupportCost.integrable_and_bound hT hη hη1 (by linarith) hell hC0 ε
    hflow htransport (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ huAE hU hspeed hsep hΩ
    hS hV hgraph A B H hA hB hH hA0 hB0 hH0 hsup hbudgeti hbudget
  have hHnonneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht
  have hb := hBarrier η hη hηb' T spre hT.le hpre htime k H hk.2.2.2.1 hk.2.2.1 hHnonneg hk.2.2.2.2
  have hεabs (i : ι) : |ε i| = 1 := by
    rcases sq_eq_one_iff.mp (hε i) with hi | hi <;> simp only [hi, abs_one, abs_neg]
  have hStreamOn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : ‖x - centers μ i t‖ < r) : perp (gradient (fun z => P (t, z)) x) = V t x :=
    hstream (t, x) (hTubeG (ClusterSupportTube.mem_tube (centers μ) i ht
      (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx.le))))
  have hComp := hCompare ε (centers μ) V P (TransportedSupportRadiusRate.angle Ω) Ω A T hεabs hP hsep
    hStreamOn (fun t ht i x hx => hDA t ht i x (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hx)))
    (fun t ht => by linarith [hsup t ht, abs_nonneg (Ω t)])
    (fun t ht => by linarith [hsup t ht, hA0 t ht])

  rcases hLabels with ⟨hZjoint, hZC1, hZODE, hflowZ, hXeq, htransportZ, hα, hKall, hJet⟩
  let ρ := fun i t x => physicalRadius ε i P (a t, Z t x)
  let q := fun i t x => fderiv ℝ (physicalRadius ε i P) (a t, Z t x) (deriv a t, u t (Z t x))
  let δ := η / 2
  have hδ : 0 < δ := (SourceBarrierPreparation.clip_bounds hη hη1).1
  have hδ1 : δ ≤ 1 := (SourceBarrierPreparation.clip_bounds hη hη1).2
  have hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t := by
    filter_upwards [hk.2.2.1, hHnonneg] with t hkt hHt
    exact add_nonneg hkt hHt
  have hPrep := SourceBarrierPreparation.barrier_bounds hCinit
    (show 0 ≤ 1 + Cr by linarith) hη hη1 hpre hT.le hk.2.2.2.1 hnn hk.2.2.2.2
  have heR : e * R ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * e by positivity)).mp hRsmall
    nlinarith only [hh]
  have heinv : e * Real.exp (-1) = 1 := by
    dsimp only [e]
    rw [← Real.exp_add]
    norm_num
  have hρ0 (i : ι) (t : ℝ) (x : Plane) : 0 ≤ ρ i t x :=
    PositiveAdaptedMaximum.physicalRadius_nonneg ε i P (a t) (Z t x)
  have hNorm (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : x ∈ essentialSupport (μ₀ i)) : ‖Z t x - centers μ i t‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using ((hKall i).2.2.2.1 t ht x hx).1
  have hρComp (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : x ∈ essentialSupport (μ₀ i)) :
      Real.exp (-1) * ‖Z t x - centers μ i t‖ ≤ ρ i t x ∧
        ρ i t x ≤ e * ‖Z t x - centers μ i t‖ :=
    hComp t ht i (Z t x) ((hNorm i t ht x hx).trans hRRc)
  have hRaw (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : x ∈ essentialSupport (μ₀ i)) : ‖Z t x - centers μ i t‖ ≤ e * ρ i t x := by
    calc
      _ = e * (Real.exp (-1) * ‖Z t x - centers μ i t‖) := by rw [← mul_assoc, heinv, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hρComp i t ht x hx).1 he.le
  have hρStop (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : x ∈ essentialSupport (μ₀ i)) : ρ i t x ≤ 1 :=
    ((hρComp i t ht x hx).2.trans ((mul_le_mul_of_nonneg_left (hNorm i t ht x hx) he.le).trans heR)).trans (by norm_num)
  have hρInit (i : ι) (x : Plane) (hx : x ∈ essentialSupport (μ₀ i)) : ρ i 0 x ≤ rb 0 := by
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hKinit := support_subset_closed (h1 i).aestronglyMeasurable Metric.isClosed_closedBall (hinitSupport i)
    have hZ0 : Z 0 x = x := IntervalContinuousFlow.forward_zero hT hU hAo hCo hRange hu hspeed hmod x
    have hc0 : centers μ i 0 = ∫ y : Plane, μ₀ i y • y :=
      IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
    have hinitNorm : ‖Z 0 x - centers μ i 0‖ ≤ Cinit * SupportScale.polynomialRadius η spre := by
      rw [hZ0, hc0]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hKinit hx
    have hpoly : 0 ≤ SupportScale.polynomialRadius η spre := by
      unfold SupportScale.polynomialRadius
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith) _)
    change ρ i 0 x ≤ SupportComparisonBarrier.radius Cb (1 + Cr) η spre k H 0
    rw [SupportComparisonBarrier.radius_initial]
    calc
      _ ≤ e * ‖Z 0 x - centers μ i 0‖ := (hρComp i 0 ht0 x hx).2
      _ ≤ e * (Cinit * SupportScale.polynomialRadius η spre) := mul_le_mul_of_nonneg_left hinitNorm he.le
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (SourceBarrierPreparation.coefficient_bounds hCinit).2.2 hpoly
        simpa only [mul_assoc, Cb, e] using hh
  have hPow (i : ι) (x : Plane) (hx : x ∈ essentialSupport (μ₀ i)) :
      AbsolutelyContinuousOnInterval (fun t => ρ i t x ^ 24) 0 T := by
    simpa only [ρ, PositiveAdaptedMaximum.physicalRadius_pow] using (hKall i).2.2.2.2.2.1 x hx
  have hJ (i : ι) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ essentialSupport (μ₀ i),
      rb t < clippedRoot δ (ρ i t x ^ 24) → HasDerivAt (fun s => clippedRoot δ (ρ i s x ^ 24)) (q i t x) t := by
    filter_upwards [hJet, ae_restrict_mem measurableSet_Ioo] with t hJt htm
    intro x hx hex
    have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
    have hex' : rb t < clippedRoot δ (scalar ε i P (a t, Z t x)) := by
      simpa only [ρ, PositiveAdaptedMaximum.physicalRadius_pow] using hex
    simpa only [ρ, q, PositiveAdaptedMaximum.physicalRadius_pow] using
      (hJt i x hx).2 δ hδ (rb t) (hPrep t ht).2.1 hex'
  have hRateLabels (i : ι) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ essentialSupport (μ₀ i),
      rb t < ρ i t x → q i t x ≤ SupportRadiusComparison.rate Cr η (spre + t) (H t) (k t) (ρ i t x) := by
    filter_upwards [hRateAE, ae_restrict_mem measurableSet_Ioo] with t hRt htm
    intro x hx hex
    have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
    let y := inverseFramePoint i (a t) (Z t x)
    have hback : framePoint i (a t) y = Z t x := Homeomorph.apply_symm_apply _ _
    have hyn : ‖y‖ = ‖Z t x - centers μ i t‖ := CenteredRotatingDensity.norm_coordinates_symm _ _ _
    have hy : ‖y‖ < Rrate := by rw [hyn]; exact (hNorm i t ht x hx).trans_lt (hRRg.trans_lt hRgRate)
    have hcontact : Real.exp 1 * η ≤ physicalRadius ε i P (a t, framePoint i (a t) y) := by
      rw [hback]
      exact (hPrep t ht).1.trans hex.le
    have hh := hRt i y hcontact hy
    change framePoint i (parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω t) y = Z t x at hback
    simp only [hback] at hh
    have hqabs : |q i t x| ≤ SupportRadiusComparison.rate Cr η (spre + t) (H t) (k t) (ρ i t x) := by
      simpa only [q, ρ, k, SourceSupportCost.cost, SupportRadiusComparison.rate, add_assoc] using hh.2
    exact (le_abs_self _).trans hqabs
  have hk0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), 0 ≤ k t :=
    hk.2.2.1.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have hρBound (i : ι) : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ essentialSupport (μ₀ i), ρ i t x ≤ rb t :=
    ClippedCharacteristicComparison.labels_le hT.le hCr.le hη.le hδ hδ1 (hρ0 i) (hPow i) hb.1
      (fun t ht => (hPrep t ht).2.1) (hρInit i) (hρStop i) hk.1 hk0 (hJ i) (hRateLabels i) hb.2.2
  intro t ht i
  have hRawFinal (x : Plane) (hx : x ∈ essentialSupport (μ₀ i)) :
      ‖Z t x - centers μ i t‖ ≤ e * rb t :=
    (hRaw i t ht x hx).trans (mul_le_mul_of_nonneg_left (hρBound i t ht x hx) he.le)
  constructor
  · apply TransportedCompactSupport.support_of_image_subset (hflowZ.inverse_at t ht) (htransportZ i t ht) (hKall i).2.2.1
    rintro _ ⟨x, hx, rfl⟩
    apply Metric.mem_closedBall.mpr
    simpa only [dist_eq_norm] using (hRawFinal x hx).trans
      (SourceBarrierPreparation.strict_raw_bound (hb.2.1 t ht).1).le
  · apply TransportedCompactSupport.support_of_image_subset (hflowZ.inverse_at t ht) (htransportZ i t ht) (hKall i).2.2.1
    rintro _ ⟨x, hx, rfl⟩
    apply Metric.mem_closedBall.mpr
    simpa only [dist_eq_norm] using (hRawFinal x hx).trans (hPrep t ht).2.2

end EulerLean.Patch.StoppedSourceSupport
