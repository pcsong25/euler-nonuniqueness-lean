import EulerLean.Patch.MatchingTransportedAdaptedMomentRateC1
import EulerLean.Patch.InitialAdaptedMoment
import EulerLean.Patch.IntegratedMomentScale

/-!
# Actual adapted moment growth from matching first-order exterior data

One receiving radius and growth constant precede every original density,
eta, elapsed time and preceding age. Current variance concentration is
an explicit independent premise. Genuine original transport and source
budget give the actual moment law; original initial datum and its raw
24th moment give the initial adapted eighth root. Only spatial matching
and smoothness are used at closed times; material caps and joint C1 stay
INTERIOR. No Pe time jet, initial adapted root, moment law, growth or
joint-time-infinity variance producer is assumed.

The integrated scalar estimate keeps forcing outside the exponential;
the final constant depends on fixed source data, never on elapsed T.
This is the adapted moment part of PDF(7.8), not a completed concentration,
physical support, common stopped-regime or manuscript theorem.
-/

noncomputable section
namespace EulerLean.Patch.MatchingSourceAdaptedMomentGrowthC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedParameterScalar HighMomentInterpolation AdaptedTimeDerivative MaterialStreamHessian
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_constants {r ell C0 Cinit Cvar : ℝ} (hr : 0<r) (hell : 0<ell)
    (hrl : r≤ell/16) (hC0 : 0≤C0) (hCinit : 0≤Cinit) (hCvar : 0≤Cvar) :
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
    {spre : ℝ} (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      Cinit * (η * (1 + spre)) ^ 8)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ j t) R → μ j t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (_hvar : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2)
    (A B H : ℝ → ℝ)
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hAA0 : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ C0)
    (_hΩbound : ∀ t ∈ Icc (0 : ℝ) T, |Ω t| ≤ C0)
    (_hPC : Continuous P)
    (_hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (_hDP : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2))
    (_hV : ∀ j, ContDiffOn ℝ 1
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ j p.1) (3*r)})
    (_hG : ∀ j, ContDiffOn ℝ 1
      (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ j p.1) (3*r)})
    (_hSlice : ∀ j t, t ∈ Icc (0 : ℝ) T →
      ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (centers μ j t) (3*r)))
    (_hdiv : ∀ j t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ j t) (3*r),
      LinearMap.trace ℝ Plane (spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t,x)).toLinearMap=0)
    (_hstream : ∀ j t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ j t) (3*r),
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
    (_hBudgetI : Integrable (RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hBudget : (∫ t in 0..T, RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0),
      let α := parameterPath (centers μ) θ Ω
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
        ParameterScalarTransport.moment (scalar ε i P) α (μ i) t ≤
          C * (η * (1 + spre + t)) ^ 8 := by
  obtain ⟨Rm,hRm,hRmHalf,hRmell,hRm1,Cm,hCm,hMt⟩ :=
    MatchingTransportedAdaptedMomentRateC1.source_uniform_moment_transport (ι := ι)
      hell hr hrl hC0 hC0 hCvar
  obtain ⟨Ri,hRi,hRir,hRiell,hRi1,hInitial⟩ :=
    InitialAdaptedMoment.source_uniform_initial_bound (ι := ι) hell hr hrl hC0 hC0
  let R := min Rm Ri
  let Croot := ((Real.exp 1)^24*Cinit)^(1/8:ℝ)
  let Kb := (1+C0)^2
  let Cg := IntegratedMomentScale.scaleConstant Cm Croot C0 Kb
  have hR : 0<R := lt_min hRm hRi
  have hRmr : R≤Rm := min_le_left _ _
  have hRir : R≤Ri := min_le_right _ _
  have hCroot : 0≤Croot := Real.rpow_nonneg (by positivity) _
  have hCg : 0≤Cg := by dsimp only [Cg,IntegratedMomentScale.scaleConstant];positivity
  refine ⟨R,hR,hRmr.trans hRmHalf,hRmr.trans hRmell,hRmr.trans hRm1,1+Cg,by positivity,?_⟩
  intro T hT ε μ μ₀ u X Y hflow htransport h1 hTop hpos hmass hc hμ hu U hU hspeed
    P c a θ Ω hθ hθΩ hΩ hε η hη hη1 spre hpre htime hinit24 hs hsep hvar
    A B H hA0 hB0 hH0 hAA0 hΩbound hPC hPSlice hDP hV hG hSlice hdiv hstream hDA hDB hDH
    hAm hBm hHm hWm hBudgetI hBudget
  have hTη : T≤η^(-1/2:ℝ) := by linarith
  have hsM (t : ℝ) (ht : t∈Icc (0:ℝ) T) (i : ι) :
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) Rm → μ i t x=0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRmr hin))
  have hsI (t : ℝ) (ht : t∈Icc (0:ℝ) T) (i : ι) :
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) Ri → μ i t x=0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRir hin))
  have hMom := hMt hT ε μ μ₀ hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed
    P c a θ Ω hθ hθΩ hΩ hε hη hη1 hsM hsep hvar A B H hA0 hB0 hH0 hAA0 hΩbound
    hPC hPSlice hDP hV hG
    (fun j t ht => hSlice j t (Ioo_subset_Icc_self ht))
    (fun j t ht => hdiv j t (Ioo_subset_Icc_self ht))
    (fun j t ht => hstream j t (Ioo_subset_Icc_self ht)) hDA hDB hDH hAm hBm hHm hWm
    le_rfl hTη hBudgetI hBudget
  let α := parameterPath (centers μ) θ Ω
  let m := fun i => ParameterScalarTransport.moment (scalar ε i P) α (μ i)
  let q := fun i => ParameterScalarTransport.rate (scalar ε i P) α (μ i) u
  let k := fun t => ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
    (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)
  have hAE_A : ∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤A t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hA0 t ht
  have hAE_B : ∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤B t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hB0 t ht
  have hAE_H : ∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤H t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht
  have hAE_W : ∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),
      0≤(RigidEnergyRateEstimate.defectBound ε μ P c a Ω t:ℝ) :=
    Eventually.of_forall fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg
  obtain ⟨hHi,hki,hk0,hprefix,_,_,_,_,_⟩ := AdaptedMomentSourceBudget.coefficients
    hT.le hη hη1 hTη hCm.le hΩ hC0 hAm hBm hHm hWm hAE_A hAE_B hAE_H hAE_W
    hBudgetI hΩbound hBudget
  have ht0 : (0:ℝ)∈Icc (0:ℝ) T := ⟨le_rfl,hT.le⟩
  have hp (i : ι) := IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht0
  have hzero (i : ι) : μ i 0=ᵐ[volume] μ₀ i := by
    filter_upwards [hflow.trajectories,htransport i 0 ht0] with x hx hh
    rwa [hx.2.1] at hh
  have hraw0 (i : ι) : (∫x:Plane,μ i 0 x*‖x-center (μ i 0)‖^24)≤Cinit*(η*(1+spre))^8 := by
    have hc0 : center (μ i 0)=∫y:Plane,μ₀ i y•y :=
      IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
    rw [hc0]
    have heq : (∫x:Plane,μ i 0 x*‖x-(∫y:Plane,μ₀ i y•y)‖^24)=
        ∫x:Plane,μ₀ i x*‖x-(∫y:Plane,μ₀ i y•y)‖^24 :=
      integral_congr_ae ((hzero i).mono fun x hx => by simp only [hx])
    rw [heq]
    exact hinit24 i
  have hP2 (i : ι) (x : Plane) (_hx : ‖x-centers μ i 0‖<2*r) :
      ContDiffAt ℝ 2 (fun y:Plane=>P (0,y)) x :=
    (hPSlice 0).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤⊤))
  have hPH (i : ι) (x : Plane) (hx : ‖x-centers μ i 0‖<2*r) :
      ‖AdaptedDerivativeBounds.secondDerivative (fun y:Plane=>P (0,y)) x‖≤C0 := by
    have hxB : x∈Metric.ball (centers μ i 0) (2*r) := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hx
    have hx3 : x∈Metric.ball (centers μ i 0) (3*r) := Metric.ball_subset_ball (by linarith) hxB
    have hv := (hSlice i 0 ht0).contDiffAt (Metric.isOpen_ball.mem_nhds hx3)
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball
      (fun x hx => hstream i 0 ht0 x (Metric.ball_subset_ball (by linarith) hx)) hxB
      (hv.differentiableAt (by simp))]
    exact (hDA 0 ht0 i x hx).trans (hAA0 0 ht0)
  have hinitRoot (i:ι) : m i 0^(1/8:ℝ)≤Croot*η*(1+spre) := by
    have hh := hInitial ε (fun j=>μ j 0) i (fun x=>P (0,x)) (θ 0) (Ω 0)
      hε (hsep 0 ht0 i) (hP2 i) (hPH i) (hΩbound 0 ht0)
      (fun j=>(hp j).1) (fun j=>(hp j).2.1) (fun j=>(hp j).2.2.1)
      (fun j=>(hp j).2.2.2) (hsI 0 ht0)
    have heq := ((hMom.1 i).2.2.2 0 ht0).2.2.2
    change m i 0=_ at heq
    rw [heq]
    exact hh.2.2.2.2.2.2.2 η spre Cinit hη hpre hCinit (hraw0 i)
  change ∀i,∀t∈Icc (0:ℝ) T,m i t≤(1+Cg)*(η*(1+spre+t))^8
  intro i t ht
  have hqd : ∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt (m i) (q i s) s :=
    hMom.2.2.mono fun s hh=>(hh i).1
  have hqb : ∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      q i s≤Cm*η*(1+η*H s)*m i s^(7/8:ℝ)+Cm*k s*m i s :=
    hMom.2.2.mono fun s hh=>(le_abs_self (q i s)).trans (hh i).2.2
  have hg := IntegratedMomentScale.bound hT.le hη hη1 hpre hCm.le hCroot hC0
    (hMom.1 i).2.2.1 (fun s hs=>hMom.2.1 s hs i) hqd hHi hki hAE_H hk0
    (hprefix T ⟨hT.le,le_rfl⟩).2.1 (hprefix T ⟨hT.le,le_rfl⟩).2.2.2 (hinitRoot i) hqb t ht
  exact hg.trans (mul_le_mul_of_nonneg_right (by linarith:Cg≤1+Cg) (by positivity))

end EulerLean.Patch.MatchingSourceAdaptedMomentGrowthC1
