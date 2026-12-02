import EulerLean.Patch.MatchingAdaptedSourceRateBoundC1
import EulerLean.Patch.IntervalActualMatchingAdaptedMomentLocal
import EulerLean.Patch.IntervalActualMatchingAdaptedMomentTransport
import EulerLean.Patch.AdaptedMomentSourceBudget
import EulerLean.Foundation.MovingBallInteriorCylinder

/-!
# Original adapted moment law from actual transport and source budget

One radius and constant precede ALL physical data. Actual original RLF
and tagged transport derive current rows and centroid jets. Actual center
continuity constructs fixed 2r cylinders inside the original moving 3r
receiving tubes. The selected-time source inequality keeps independently
frozen point and receiving indices for B, and the SAME original scalar.

Closed moment C0 and compact-interior rate L1 are derived independently
of any global rate budget. The genuine source coefficient budget and
selected-time estimate THEN give global rate L1; only afterwards is the
closed physical moment AC/FTC theorem applied. No moment law, incoming
jet, global rate L1, fixed cylinder or Pe time derivative is assumed.
Variance concentration and the common stopped geometry remain honest
inputs. No completed concentration or manuscript theorem is asserted.
-/



noncomputable section
namespace EulerLean.Patch.MatchingTransportedAdaptedMomentRateC1

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedParameterScalar ActualAdaptedTimeCost HighMomentInterpolation
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The natural physical moment has true AC/FTC and the actual source
rate bound. Its equality with the rotating-density adapted moment holds
at every physical time, and every such moment is nonnegative. -/
theorem source_uniform_moment_transport {ell r A0 Ω0 Cvar : ℝ}
    (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) (hCvar : 0 ≤ Cvar) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ R ≤ 1 ∧ ∃ C > 0,
      ∀ {T : ℝ} (_hT : 0 < T)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (_h1 : ∀ j, MemLp (μ₀ j) 1 volume) (_hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (_hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (_hmass : ∀ j, (∫ x : Plane, μ₀ j x) = 1) (_hc : ∀ j, HasCompactSupport (μ₀ j))
    (_hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (θ Ω : ℝ → ℝ)
    (_hθ : AbsolutelyContinuousOnInterval θ 0 T)
    (_hθΩ : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), deriv θ t = Ω t)
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hε : ∀ j, |ε j| = 1) {η : ℝ} (_hη : 0 < η) (_hη1 : η ≤ 1)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ j t) R → μ j t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (_hvar : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2)
    (A B H : ℝ → ℝ)
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hAA0 : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A0)
    (_hΩbound : ∀ t ∈ Icc (0 : ℝ) T, |Ω t| ≤ Ω0)
    (_hPC : Continuous P)
    (_hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (_hDP : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2))
    (_hV : ∀ j, ContDiffOn ℝ 1
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ j p.1) (3*r)})
    (_hG : ∀ j, ContDiffOn ℝ 1
      (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ j p.1) (3*r)})
    (_hSlice : ∀ j t, t ∈ Ioo (0 : ℝ) T →
      ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (centers μ j t) (3*r)))
    (_hdiv : ∀ j t, t ∈ Ioo (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ j t) (3*r),
      LinearMap.trace ℝ Plane (spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)).toLinearMap=0)
    (_hstream : ∀ j t, t ∈ Ioo (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ j t) (3*r),
      perp (gradient (fun z => P (t,z)) x)=ClusterVarianceDynamics.exteriorField ε μ u t x)
    (_hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A t)
    (_hB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) (t, x)‖ ≤ B t)
    (_hH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H t)
    (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hWm : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ))
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    {Cbudget : ℝ} (_hCbudget : Ω0 ≤ Cbudget)
    (_hTη : T ≤ η ^ (-1 / 2 : ℝ))
    (_hBudgetI : Integrable (RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ Cbudget),
      let α := parameterPath (centers μ) θ Ω
      let m := fun i => ParameterScalarTransport.moment (scalar ε i P) α (μ i)
      let q := fun i => ParameterScalarTransport.rate (scalar ε i P) α (μ i) u
      (∀ i, Integrable (fun x : Plane => μ₀ i x * scalar ε i P (α 0, x)) volume ∧
        Integrable (q i) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
        AbsolutelyContinuousOnInterval (m i) 0 T ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          Integrable (fun x : Plane => μ i t x * scalar ε i P (α t, x)) volume ∧
          m i t = (∫ x : Plane, μ₀ i x * scalar ε i P (α 0, x)) + ∫ s in 0..t, q i s ∧
          let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
          Integrable (fun y : Plane => CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t) y *
            adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12 y) volume ∧
          m i t = adaptedMoment (CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t))
            S (centers μ i t) (θ t) (ε i) (Ω t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ m i t) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (m i) (q i t) t ∧
        Integrable (fun x : Plane => μ i t x * fderiv ℝ (scalar ε i P) (α t, x) (deriv α t, u t x)) volume ∧
        |q i t| ≤ C * η * (1 + η * H t) * m i t ^ (7 / 8 : ℝ) +
          C * cost η (A t) (B t) (H t) (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t) * m i t) := by
  obtain ⟨R, hR, hRr, hRell, hR1, C, hC, hRate⟩ :=
    MatchingAdaptedSourceRateBoundC1.source_uniform_rate_bound (ι := ι) hell hr hrl hA0 hΩ0 hCvar
  have hRr' : R < r := hRr.trans_lt (half_lt_self hr)
  refine ⟨R, hR, hRr, hRell, hR1, C, hC, ?_⟩
  intro T hT ε μ μ₀ u X Y hflow htransport h1 hTop hpos hmass hc hμ hu U hU hspeed
    P c a θ Ω hθ hθΩ hΩ hε η hη hη1 hs hsep hvar A B H hA0' hB0 hH0 hAA0 hΩbound
    hPC hPSlice hDP hV hG hSlice hdiv hstream hDA hDB hDH hAm hBm hHm hWm Cbudget hCbudget hTη hBudgetI hBudget
  let b := centers μ
  let α := parameterPath b θ Ω
  let m := fun i => ParameterScalarTransport.moment (scalar ε i P) α (μ i)
  let q := fun i => ParameterScalarTransport.rate (scalar ε i P) α (μ i) u
  let V := Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)
  have hcent (j : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport j)
    (memLp_one_iff_integrable.mp (h1 j)) (hc j) (hμ j) hu hU hspeed
  have hbC (j : ι) : ContinuousOn (b j) (Icc (0 : ℝ) T) := by
    have hbc : ContinuousOn (TransportMoment.centroid (μ j)) (Icc (0 : ℝ) T) := by
      simpa only [uIcc_of_le hT.le] using (hcent j).2.1.continuousOn
    exact hbc.congr (fun _ _ => rfl)
  have hsmall (j : ι) :
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b j p.1) r} ⊆
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b j p.1) (3*r)} := by
    intro p hp
    exact ⟨hp.1,Metric.ball_subset_ball (by linarith) hp.2⟩
  have hLocal (i : ι) := IntervalActualMatchingAdaptedMomentLocal.moment_transport_local
    hT hflow ε μ μ₀ htransport (fun j => memLp_one_iff_integrable.mp (h1 j)) hc hμ hu hU hspeed
    hθ hΩ i hr hell hrl hRr' (fun t ht => hs t ht i) (fun t ht => hsep t ht i)
    hPC hPSlice hDP ((hV i).mono (hsmall i))
    (fun t ht => (hSlice i t ht).mono (Metric.ball_subset_ball (by linarith)))
    (fun t ht x hx => hdiv i t ht x (Metric.ball_subset_ball (by linarith) hx))
    (fun p ht hx => hstream i p.1 ht p.2 (Metric.ball_subset_ball (by linarith) hx))
  have hCylinder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (j : ι) :
      ∃ I : Set ℝ, IsOpen I ∧ t ∈ I ∧ I ⊆ Ioo (0 : ℝ) T ∧
        I ×ˢ Metric.ball (b j t) (2*r) ⊆
          {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b j p.1) (3*r)} :=
    MovingBallInteriorCylinder.exists_two_three (hbC j) ht hr
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport j)
      (h1 j) (hTop j) (hpos j) (hmass j) ht
  have hΩHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hθHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt θ (Ω t) t := by
    filter_upwards [hθ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      hθΩ, ae_restrict_mem measurableSet_Ioo] with t ht heq htm
    rw [← heq]
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hAE : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
      Integrable (fun x : Plane => μ i t x * fderiv ℝ (scalar ε i P) (α t,x) (deriv α t,u t x)) volume ∧
      |q i t| ≤ C*η*(1+η*H t)*(m i t)^(7/8:ℝ)+
        C*cost η (A t) (B t) (H t) (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)*(m i t) := by
    filter_upwards [ae_all_iff.mpr (fun j => (hcent j).2.2.1),hΩHD,hθHD,
      hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hbt hΩt hθt hut htm
    have ht := Ioo_subset_Icc_self htm
    choose I hI htI hIS hIT using hCylinder t htm
    have hVC (j : ι) : ContDiffOn ℝ 1 V (I j ×ˢ Metric.ball (b j t) (2*r)) :=
      (hV j).mono (hIT j)
    have hGC (j : ι) : ContDiffOn ℝ 1 (spatialJacobian V) (I j ×ˢ Metric.ball (b j t) (2*r)) :=
      (hG j).mono (hIT j)
    have hSC (j : ι) (s : ℝ) (hs : s ∈ I j) :
        ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u s) (Metric.ball (b j t) (2*r)) :=
      (hSlice j s (hIS j hs)).mono (fun x hx =>
        (hIT j (show (s,x) ∈ I j ×ˢ Metric.ball (b j t) (2*r) from ⟨hs,hx⟩)).2)
    intro i
    have hh := hRate ε μ u P c a θ Ω t η (A t) (B t) (H t) U hε
      (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1)
      (fun j => (hp t ht j).2.2.1) (fun j => (hp t ht j).2.2.2) hut (hspeed t ht)
      hη.le hη1 (hA0' t ht) (hAA0 t ht) (hB0 t ht) (hH0 t ht) (hΩbound t ht)
      (hs t ht) (hsep t ht) (hvar t ht) hbt hθt hΩt I hI htI hVC hGC hSC
      (fun j s hs x hx => hdiv j s (hIS j hs) x (hIT j (show (s,x) ∈ I j ×ˢ Metric.ball (b j t) (2*r) from ⟨hs,hx⟩)).2)
      (fun j s hs => (hPSlice s).contDiffOn)
      (fun j s hs x hx => hstream j s (hIS j hs) x (hIT j (show (s,x) ∈ I j ×ˢ Metric.ball (b j t) (2*r) from ⟨hs,hx⟩)).2)
      (hDA t ht) (hDB t htm) (hDH t ht) i
    have heq := ((hLocal i).2.2.1 t ht).2.2
    change m i t = adaptedMoment (CenteredRotatingDensity.density (μ i t) (b i t) (θ t))
      (regularPointStream ε (fun j => b j t) i (fun x => P (t,x))) (b i t) (θ t) (ε i) (Ω t) at heq
    refine ⟨hh.1,?_⟩
    rw [heq]
    exact hh.2.2.2
  have hqI (i : ι) : Integrable (q i) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    apply AdaptedMomentSourceBudget.integrable_rate hT.le hη hη1 hTη hC.le hΩ
      (hΩ0.trans hCbudget) hAm hBm hHm hWm
      (ae_restrict_mem measurableSet_Icc |>.mono fun t ht => hA0' t ht)
      (ae_restrict_mem measurableSet_Icc |>.mono fun t ht => hB0 t ht)
      (ae_restrict_mem measurableSet_Icc |>.mono fun t ht => hH0 t ht)
      (Eventually.of_forall fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg)
      hBudgetI (fun t ht => (hΩbound t ht).trans hCbudget) hBudget
      (hLocal i).2.1 (fun s hs t ht hst => ((hLocal i).2.2.2 s hs t ht hst.le).1)
    exact hAE.mono fun t ht => (ht i).2
  have hTest (i : ι) := IntervalActualMatchingAdaptedMomentTransport.moment_transport
    hT hflow ε μ μ₀ htransport (fun j => memLp_one_iff_integrable.mp (h1 j)) hc hμ hu hU hspeed
    hθ hΩ i hr hell hrl hRr' (fun t ht => hs t ht i) (fun t ht => hsep t ht i)
    hPC hPSlice hDP ((hV i).mono (hsmall i))
    (fun t ht => (hSlice i t ht).mono (Metric.ball_subset_ball (by linarith)))
    (fun t ht x hx => hdiv i t ht x (Metric.ball_subset_ball (by linarith) hx))
    (fun p ht hx => hstream i p.1 ht p.2 (Metric.ball_subset_ball (by linarith) hx)) (hqI i)
  refine ⟨fun i => ⟨(hTest i).2.1,hqI i,(hTest i).2.2.1,(hTest i).2.2.2.2⟩,?_,?_⟩
  · intro t ht i
    exact integral_nonneg_of_ae ((hp t ht i).2.2.1.mono fun x hx =>
      mul_nonneg hx (by unfold scalar adaptedPower; positivity))
  · filter_upwards [hAE,ae_all_iff.mpr (fun i => (hTest i).2.2.2.1)] with t ht hd
    intro i
    exact ⟨hd i,(ht i).1,(ht i).2⟩

end EulerLean.Patch.MatchingTransportedAdaptedMomentRateC1
