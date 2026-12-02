import EulerLean.Patch.SourceVarianceConcentration
import EulerLean.Patch.TransportedAdaptedMomentRate
import EulerLean.Patch.InitialAdaptedMoment
import EulerLean.Patch.IntegratedAdaptedTimeCost
import EulerLean.Patch.IntegratedMomentScale

/-!
# Actual adapted moment growth from the source energy and cost hypotheses

Source: (7.7)--(7.8), PDF pp.77--79. One radius, core threshold and growth
constant precede all transported data and physical times. The actual
variance bound, moment differential equation, initial adapted root and
integrated temporal cost are derived inside the proof. The original
local stream is still provided as data; its construction from the paper's
exterior field and the support bootstrap remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.SourceAdaptedMomentGrowth

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedParameterScalar HighMomentInterpolation
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ 1 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C > 0,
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
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (P : ℝ × Plane → ℝ)
    (J : ℝ → ι → Set ℝ) (_hJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, IsOpen (J t i))
    (_htJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, t ∈ J t i)
    (_hV : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (J t i ×ˢ Metric.ball (centers μ i t) (2 * r)))
    (_hdiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ i s, s ∈ J t i →
      ∀ x ∈ Metric.ball (centers μ i t) (2 * r), LinearMap.trace ℝ Plane
        (MaterialStreamHessian.spatialJacobian
          (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (s, x)).toLinearMap = 0)
    (_hP : ∀ t ∈ Icc (0 : ℝ) T, ∀ i s, s ∈ J t i →
      ∀ x ∈ Metric.ball (centers μ i t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (_hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ i s, s ∈ J t i →
      ∀ x ∈ Metric.ball (centers μ i t) (2 * r), perp (gradient (fun y : Plane => P (s, y)) x) =
        ClusterVarianceDynamics.exteriorField ε μ u s x)
    (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
    (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (θ : ℝ → ℝ) (_hθ : AbsolutelyContinuousOnInterval θ 0 T)
    (_hθΩ : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), deriv θ t = Ω t)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T))) (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hW : AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.ball (centers μ i t) (2 * r) →
      ‖fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) (t, x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centers μ i t‖ < 2 * r →
      ‖MaterialStreamHessian.spatialHessian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H t)
    (_hbudgeti : Integrable (RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0),
      let α := parameterPath (centers μ) θ Ω
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
        ParameterScalarTransport.moment (scalar ε i P) α (μ i) t ≤
          C * (η * (1 + spre + t)) ^ 8 := by
  let Cv := VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit
  have hCv : 0 ≤ Cv := VarianceConcentration.boundConstant_nonneg (Nat.cast_nonneg _) hell hC0 hCinit
  obtain ⟨Rm, hRm, hRmHalf, hRmell, hRm1, Cm, hCm, hMt⟩ :=
    TransportedAdaptedMomentRate.source_uniform_moment_transport (ι := ι) hell hr hrl hC0 hC0 hCv
  obtain ⟨Ri, hRi, hRir, hRiell, hRi1, hInitial⟩ :=
    InitialAdaptedMoment.source_uniform_initial_bound (ι := ι) hell hr hrl hC0 hC0
  obtain ⟨η₀, hη₀, hη01, hη0r, hVariance⟩ :=
    SourceVarianceConcentration.exists_core_threshold (ι := ι) hr hell hrl hC0 hCinit
  let R := min Rm Ri
  let Croot := ((Real.exp 1) ^ 24 * Cinit) ^ (1 / 8 : ℝ)
  let Kb := (1 + C0) ^ 2
  let Cg := IntegratedMomentScale.scaleConstant Cm Croot C0 Kb
  have hR : 0 < R := lt_min hRm hRi
  have hRmr : R ≤ Rm := min_le_left _ _
  have hRir : R ≤ Ri := min_le_right _ _
  have hRr : R < r := (hRmr.trans hRmHalf).trans_lt (half_lt_self hr)
  have hCroot : 0 ≤ Croot := Real.rpow_nonneg (by positivity) _
  have hCg : 0 ≤ Cg := by dsimp only [Cg, IntegratedMomentScale.scaleConstant]; positivity
  refine ⟨R, hR, hRmr.trans hRmHalf, hRmr.trans hRm1, η₀, hη₀, hη01, 1 + Cg, by positivity, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ hu U hU hspeed hs hsep
    P J hJ htJ hV hdiv hP hstream A B H c a Ω hΩ θ hθ hθΩ hA hB hH hW
    hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hη1 : η ≤ 1 := (hηη.trans hη01).le
  have hTη : T ≤ η ^ (-1 / 2 : ℝ) := by linarith
  have hAA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : A t ≤ C0 := by
    linarith [hsup t ht, abs_nonneg (Ω t)]
  have hΩb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |Ω t| ≤ C0 := by
    linarith [hsup t ht, hA0 t ht]
  have hεabs (i : ι) : |ε i| = 1 := by
    have hh : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  have hAE_A : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hA0 t ht
  have hAE_B : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hB0 t ht
  have hAE_H : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hH0 t ht
  have hAE_W : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      0 ≤ (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ) :=
    Eventually.of_forall fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg
  have hvarAll := hVariance hη hηη hT hR hRr ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hμ hu hU hspeed hs hsep
    P J hJ htJ hV hdiv hP hstream A B H c a hΩ hA hB hH hW hA0 hB0 hAE_H hsup hDA hDB hbudgeti hbudget
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (∑ i, variance (μ i t)) ≤ Cv * η ^ 2 :=
    (hvarAll t ht).2.1
  have hsM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Rm → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRmr hin))
  have hsI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Ri → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRir hin))
  have hMom := hMt hT ε μ μ₀ hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed
    P c a θ Ω hθ hθΩ hΩ hεabs hη.le hη1 hsM hsep hvar A B H hA0 hB0 hH0 hAA hΩb
    J hJ htJ hV hP hstream (fun t ht i x hx => hDA t ht i x
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)) hDB hDH
  let α := parameterPath (centers μ) θ Ω
  let m := fun i => ParameterScalarTransport.moment (scalar ε i P) α (μ i)
  let q := fun i => ParameterScalarTransport.rate (scalar ε i P) α (μ i) u
  let k := fun t => ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
    (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)
  have hcost := IntegratedAdaptedTimeCost.cost_integrable_and_integral_bound hT.le hη hη1 hTη
    hΩ hC0 hA hB hH hW hAE_A hAE_B hAE_H hAE_W hbudgeti hΩb hbudget
  have hK : (∫ t in 0..T, k t) ≤ Kb := by
    have hh := (hcost.2.2 T ⟨hT.le, le_rfl⟩).2
    have hp : η ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hη.le hη1 (by norm_num)
    have hb := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1 + C0)
    dsimp only [Kb]
    nlinarith
  have hcomp := RotationCost.budget_components_integrable hA hB hH hW hAE_A hAE_B hAE_H hAE_W hbudgeti
  have hHi : Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)) := hcomp.2.2.1
  have hHiBound : (∫ t in 0..T, H t) ≤ C0 := by
    have hle : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), H t ≤
        RotationCost.budget A B H (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t := by
      filter_upwards [hAE_A, hAE_B, hAE_W] with t ha hb hw
      dsimp only [RotationCost.budget]
      nlinarith [sq_nonneg (H t), abs_nonneg (deriv Ω t)]
    exact (intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hHi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hbudgeti) hle).trans hbudget
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hp (i : ι) := IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht0
  have hzero (i : ι) : μ i 0 =ᵐ[volume] μ₀ i := by
    filter_upwards [hflow.trajectories, htransport i 0 ht0] with x hx hh
    rwa [hx.2.1] at hh
  have hraw0 (i : ι) : (∫ x : Plane, μ i 0 x * ‖x - center (μ i 0)‖ ^ 24) ≤ Cinit * (η * (1 + spre)) ^ 8 := by
    have hc0 : center (μ i 0) = ∫ y : Plane, μ₀ i y • y :=
      IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
    rw [hc0]
    have heq : (∫ x : Plane, μ i 0 x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) =
        ∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24 :=
      integral_congr_ae ((hzero i).mono fun x hx => by simp only [hx])
    rw [heq]
    exact hinit24 i
  have hP2 (i : ι) (x : Plane) (hx : ‖x - centers μ i 0‖ < 2 * r) :
      ContDiffAt ℝ 2 (fun y : Plane => P (0, y)) x :=
    ((hP 0 ht0 i 0 (htJ 0 ht0 i) x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hPH (i : ι) (x : Plane) (hx : ‖x - centers μ i 0‖ < 2 * r) :
      ‖AdaptedDerivativeBounds.secondDerivative (fun y : Plane => P (0, y)) x‖ ≤ C0 := by
    have hxB : x ∈ Metric.ball (centers μ i 0) (2 * r) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hv := (hV 0 ht0 i).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨htJ 0 ht0 i, hy⟩)
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball
      (hstream 0 ht0 i 0 (htJ 0 ht0 i)) hxB
      ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).differentiableAt (by simp))]
    exact (hDA 0 ht0 i x hxB).trans (hAA 0 ht0)
  have hinitRoot (i : ι) : m i 0 ^ (1 / 8 : ℝ) ≤ Croot * η * (1 + spre) := by
    have hh := hInitial ε (fun j => μ j 0) i (fun x => P (0, x)) (θ 0) (Ω 0)
      hεabs (hsep 0 ht0 i) (hP2 i) (hPH i) (hΩb 0 ht0)
      (fun j => (hp j).1) (fun j => (hp j).2.1) (fun j => (hp j).2.2.1)
      (fun j => (hp j).2.2.2) (hsI 0 ht0)
    have heq := ((hMom.1 i).2.2.2 0 ht0).2.2.2
    change m i 0 = _ at heq
    rw [heq]
    exact hh.2.2.2.2.2.2.2 η spre Cinit hη hpre hCinit (hraw0 i)
  change ∀ i, ∀ t ∈ Icc (0 : ℝ) T, m i t ≤ (1 + Cg) * (η * (1 + spre + t)) ^ 8
  intro i t ht
  have hqd : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt (m i) (q i s) s :=
    hMom.2.2.mono fun s hh => (hh i).1
  have hqb : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      q i s ≤ Cm * η * (1 + η * H s) * m i s ^ (7 / 8 : ℝ) + Cm * k s * m i s :=
    hMom.2.2.mono fun s hh => (le_abs_self (q i s)).trans (hh i).2.2
  have hg := IntegratedMomentScale.bound hT.le hη hη1 hpre hCm.le hCroot hC0
    (hMom.1 i).2.2.1 (fun s hs => hMom.2.1 s hs i) hqd hHi hcost.1 hAE_H hcost.2.1
    hHiBound hK (hinitRoot i) hqb t ht
  exact hg.trans (mul_le_mul_of_nonneg_right (by linarith : Cg ≤ 1 + Cg) (by positivity))

end EulerLean.Patch.SourceAdaptedMomentGrowth
