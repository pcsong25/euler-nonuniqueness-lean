import EulerLean.Patch.MatchingSourceRadiusGrowthC1
import EulerLean.Patch.MatchingSourceLabelRegularityC1
import EulerLean.Patch.MatchingSourceRadiusComparabilityC1
import EulerLean.Patch.InteriorClippedCharacteristicComparison
import EulerLean.Patch.SourceBarrierPreparation
import EulerLean.Patch.SupportBarrierSupersolution

/-!
# Actual stopped support improvement from interior C1 field data

Source PDF pp.79--80, the comparison after (7.9). ONE support stop,
strictly larger observation radius, eta threshold and final constant
precede ALL original times, densities, phases and histories. Actual
source concentration/moment growth and honest moving cylinders derive
the support material rate. The SAME original continuous Osgood drift
supplies the true classical representative, exact transports and ALL
initial essential labels before the characteristic comparison.

The source budget proves genuine k/H integrability and prefix bounds.
The literal manuscript barrier is an actual AC supersolution. Its true
strict initial allowance follows from Cbar=1+exp(1)*(Cinit+1) and positive
polynomial radius, before the local-AC excursion comparison is applied.
Closed scalar continuity and genuine compact-INTERIOR label AC suffice;
no potential time jet, global closed label/max AC, radius ODE, current
moment, cost, comparison or desired support certificate is an input.

ALL original closed times have BOTH a half-stop carrier and the original
polynomial carrier. The provisional stop, separation, actual C1 field
and genuine source budget remain hypotheses; removing that stop and
constructing the finite histories are later steps. Actual material B
retains independent frozen/receiving indices ONLY in the open interval.
The same auxiliary stream is used, with its genuine cutoff curl retained.
-/

noncomputable section
namespace EulerLean.Patch.MatchingStoppedSourceSupportC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate
  SourceEssentialSupport ClippedScalarRadius MaterialStreamHessian
open scoped ENNReal Topology

theorem exists_constants {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < r ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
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
        (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
        (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
        (P : ℝ × Plane → ℝ) (_hP : Continuous P)
        (_hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x)))
        (_hDP : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1, x)) p.2))
        (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hG : ∀ i, ContDiffOn ℝ 1
          (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
        (_hmatch : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
          perp (gradient (fun z => P (t, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x)
        (A B H : ℝ → ℝ) (c vframe : ℝ → Plane) {Ω : ℝ → ℝ}
        (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hWm : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ))
          ((volume : Measure ℝ).restrict (Icc 0 T)))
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
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ)) Ω)
          ((volume : Measure ℝ).restrict (Icc 0 T)))
        (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
          (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t : ℝ)) Ω t) ≤ C0),
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R/2) → μ i t x = 0) ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre+t)) → μ i t x = 0) := by
  obtain ⟨Rg,hRg,hRgr,hRgell,hRg1,Rrate,hRgRate,hRrateHalf,hRrateEll,ηg,hηg,hηg1,hηgr,Cr,hCr,hRate⟩ :=
    MatchingSourceRadiusGrowthC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨Rc,hRc,hRcr,hRcell,hCompare⟩ :=
    MatchingSourceRadiusComparabilityC1.exists_radius (ι := ι) hr hell hrl hC0
  let e := Real.exp 1
  let R := min (Rg/2) (min Rc (1/(2*e)))
  let Cb := SourceBarrierPreparation.coefficient Cinit
  let M := (1+C0)^2+C0
  have he : 0 < e := Real.exp_pos _
  have hR : 0 < R := lt_min (half_pos hRg) (lt_min hRc (by dsimp only [e]; positivity))
  have hRRg : R ≤ Rg := (min_le_left _ _).trans (half_le_self hRg.le)
  have hRRc : R ≤ Rc := (min_le_right _ _).trans (min_le_left _ _)
  have hRsmall : R ≤ 1/(2*e) := (min_le_right _ _).trans (min_le_right _ _)
  have hRr : R < r := by linarith [hRRg,hRgr]
  have hCb : 1 ≤ Cb := (SourceBarrierPreparation.coefficient_bounds hCinit).1
  have hCbpos : 0 < Cb := zero_lt_one.trans_le hCb
  obtain ⟨ηb,hηb,hηb1,hBarrier⟩ := SupportBarrierSupersolution.exists_threshold
    (M := M) hCr.le hCb (show 0 < R/(2*e) by positivity)
  let η₀ := min ηg ηb
  let C := e*Cb*Real.exp ((1+Cr)*M)
  refine ⟨R,hR,by dsimp only [R]; linarith [min_le_left (Rg/2) (min Rc (1/(2*e)))],
    hRRg.trans hRg1,η₀,lt_min hηg hηb,(min_le_left _ _).trans_lt hηg1,(min_le_left _ _).trans_lt hηgr,C,by dsimp only [C]; positivity,?_⟩
  intro η T hη hηη hT ε μ μ₀ hε hεsum u X Y hflow htransport h1 hTop hpos hheight hmass hc
    hinit spre hpre htime hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod
    hs hsep P hP hPSlice hDP hV hG hmatch A B H c vframe Ω hΩ hAm hBm hHm hWm
    hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hηg' : η < ηg := hηη.trans_le (min_le_left _ _)
  have hηb' : η < ηb := hηη.trans_le (min_le_right _ _)
  have hη1 : η ≤ 1 := hηg'.le.trans hηg1.le
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsepRev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : ι) (hji : j ≠ i) :
      ell ≤ ‖centers μ i t-centers μ j t‖ := hsep t ht i j hji.symm
  have hsG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane),x ∉ Metric.closedBall (centers μ i t) Rg → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRRg hin))
  have hRateAE := hRate hη hηg' hT ε μ μ₀ hε hεsum hflow htransport h1 hTop hpos hheight hmass hc
    hinit hpre htime hinit24 hμ huAE hU hspeed hsG hsep P hP hPSlice hDP hV hG hmatch
    A B H c vframe hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup hDA hDB hDH hBudgetI hBudget
  have hLabels := MatchingSourceLabelRegularityC1.label_regularity hT hr hell hrl hRr hU hAo hCo hRange
    hflow htransport h1 hpos hmass hc hμ hu hspeed hmod hs hsepRev hΩ ε hP hPSlice hDP hV hmatch
  let Z := IntervalContinuousFlow.forward T u
  let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
  let k := fun t => ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
    (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t) (Ω t) (deriv Ω t)
  let rb := SupportComparisonBarrier.radius Cb (1+Cr) η spre k H
  have hΩb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |Ω t| ≤ C0 := by linarith [hsup t ht,hA0 t ht]
  have hHnonneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),0 ≤ H t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht
  have hCoeffs := AdaptedMomentSourceBudget.coefficients hT.le hη hη1 (by linarith : T ≤ η^(-1/2:ℝ))
    (C := 1) (by norm_num) hΩ hC0 hAm hBm hHm hWm
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hA0 t ht)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hB0 t ht) hHnonneg
    (Eventually.of_forall fun t => (RigidEnergyRateEstimate.defectBound ε μ P c vframe Ω t).coe_nonneg)
    hBudgetI hΩb hBudget
  have hHi : Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)) := hCoeffs.1
  have hki : Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)) := hCoeffs.2.1
  have hk0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),0 ≤ k t := hCoeffs.2.2.1
  have hkHi : Integrable (fun t => k t+H t) ((volume : Measure ℝ).restrict (Icc 0 T)) := hki.add hHi
  have hkHbound : (∫t in 0..T,k t+H t) ≤ M := by
    rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hki)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hHi)]
    have hh := hCoeffs.2.2.2.1 T ⟨hT.le,le_rfl⟩
    exact add_le_add hh.2.2.2 hh.2.1
  have hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),0 ≤ k t+H t := by
    filter_upwards [hk0,hHnonneg] with t hkt hHt
    exact add_nonneg hkt hHt
  have hb := hBarrier η hη hηb' T spre hT.le hpre htime k H hkHi hk0 hHnonneg hkHbound
  have hεabs (i : ι) : |ε i| = 1 := by
    have hh : |ε i|^2=1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  have hStreamOn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : ‖x-centers μ i t‖ < r) :
      perp (gradient (fun z => P (t,z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x :=
    hmatch i t ht x (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hx.trans (by linarith : r < 3*r)))
  have hComp := hCompare ε (centers μ) (ClusterVarianceDynamics.exteriorField ε μ u) P
    (TransportedSupportRadiusRate.angle Ω) Ω A T hεabs hPSlice hsepRev hStreamOn
    (fun t ht i x hx => hDA t ht i x (hx.trans (by linarith : r < 2*r)))
    (fun t ht => by linarith [hsup t ht,abs_nonneg (Ω t)]) hΩb
  rcases hLabels with ⟨hZjoint, hZC1, hZODE, hflowZ, hXeq, htransportZ, hα, hKall, hJet⟩
  let ρ := fun i t x => physicalRadius ε i P (a t, Z t x)
  let q := fun i t x => fderiv ℝ (physicalRadius ε i P) (a t, Z t x) (deriv a t, u t (Z t x))
  let δ := η / 2
  have hδ : 0 < δ := (SourceBarrierPreparation.clip_bounds hη hη1).1
  have hδ1 : δ ≤ 1 := (SourceBarrierPreparation.clip_bounds hη hη1).2
  have hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t := by
    filter_upwards [hk0, hHnonneg] with t hkt hHt
    exact add_nonneg hkt hHt
  have hPrep := SourceBarrierPreparation.barrier_bounds hCinit
    (show 0 ≤ 1 + Cr by linarith) hη hη1 hpre hT.le hkHi hnn hkHbound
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
  have hρInit (i : ι) (x : Plane) (hx : x ∈ essentialSupport (μ₀ i)) : ρ i 0 x < rb 0 := by
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hKinit := support_subset_closed (h1 i).aestronglyMeasurable Metric.isClosed_closedBall (hinitSupport i)
    have hZ0 : Z 0 x = x := IntervalContinuousFlow.forward_zero hT hU hAo hCo hRange hu hspeed hmod x
    have hc0 : centers μ i 0 = ∫ y : Plane, μ₀ i y • y :=
      IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
    have hinitNorm : ‖Z 0 x - centers μ i 0‖ ≤ Cinit * SupportScale.polynomialRadius η spre := by
      rw [hZ0, hc0]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hKinit hx
    have hpoly : 0 < SupportScale.polynomialRadius η spre := by
      unfold SupportScale.polynomialRadius
      exact mul_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos (by linarith) _)
    change ρ i 0 x < SupportComparisonBarrier.radius Cb (1 + Cr) η spre k H 0
    rw [SupportComparisonBarrier.radius_initial]
    calc
      _ ≤ e * ‖Z 0 x - centers μ i 0‖ := (hρComp i 0 ht0 x hx).2
      _ ≤ e * (Cinit * SupportScale.polynomialRadius η spre) := mul_le_mul_of_nonneg_left hinitNorm he.le
      _ < _ := by
        have hStrict : e*Cinit < Cb := by dsimp only [Cb,e,SourceBarrierPreparation.coefficient]; linarith [Real.exp_pos (1:ℝ)]
        simpa only [mul_assoc] using mul_lt_mul_of_pos_right hStrict hpoly
  have hPowC (i : ι) (x : Plane) (hx : x ∈ essentialSupport (μ₀ i)) :
      ContinuousOn (fun t => ρ i t x ^ 24) (Icc (0 : ℝ) T) := by
    have hh := (hKall i).2.2.2.2.2.1.comp
      (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht,hx⟩)
    simpa only [ρ,PositiveAdaptedMaximum.physicalRadius_pow,Function.comp_def,id_eq] using hh
  have hPowLocal (i : ι) (x : Plane) (hx : x ∈ essentialSupport (μ₀ i))
      (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) T) (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) T) (hld : l ≤ d) :
      AbsolutelyContinuousOnInterval (fun t => ρ i t x ^ 24) l d := by
    simpa only [ρ,PositiveAdaptedMaximum.physicalRadius_pow] using
      ((hKall i).2.2.2.2.2.2.2 l hl d hd hld x hx).1
  have hδInit : δ < rb 0 := by
    have hηle : η ≤ Real.exp 1*η := le_mul_of_one_le_left hη.le (Real.one_le_exp_iff.mpr (by norm_num))
    exact (half_lt_self hη).trans_le (hηle.trans (hPrep 0 ⟨le_rfl,hT.le⟩).1)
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
      simpa only [q, ρ, k, SupportRadiusComparison.rate, add_assoc] using hh.2
    exact (le_abs_self _).trans hqabs
  have hkInterior : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), 0 ≤ k t :=
    hk0.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have hρBound (i : ι) : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ essentialSupport (μ₀ i), ρ i t x ≤ rb t :=
    InteriorClippedCharacteristicComparison.labels_le hT.le hCr.le hη.le hδ (hρ0 i) (hPowC i) (hPowLocal i) hb.1
      (fun t ht => (hPrep t ht).2.1) hδInit (hρInit i) (hρStop i) hki hkInterior (hJ i) (hRateLabels i) hb.2.2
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


end EulerLean.Patch.MatchingStoppedSourceSupportC1
