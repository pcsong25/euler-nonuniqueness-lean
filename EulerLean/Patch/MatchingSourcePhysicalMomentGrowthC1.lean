import EulerLean.Patch.MatchingSourceAdaptedMomentGrowthC1

/-!
# Actual physical moment24 growth from first-order matching exterior data

Source: PDF p.79, (7.8). One receiving radius and one growth constant
precede ALL scales, elapsed times, preceding ages, original flows and
density data. A SINGLE angle is constructed as the primitive of the
actual AC rotation. Genuine closed-time spatial matching determines the
actual stream Hessian, and the proved uniform adapted-radius bounds and
measure-preserving rotating coordinates compare the physical moment24
with the SAME actual adapted moment.

Current variance concentration is an explicit independent source input.
No angle path/jet, radius comparison, initial adapted root, moment law,
growth estimate, joint-time-infinity exterior or variance producer is
assumed. Pe has only global C0, smooth spatial slices and actual spatial
derivative C0. Material bounds and joint C1 remain INTERIOR, with the
independent frozen/receiving indices unchanged. Forcing stays outside
the exponential and the final constant is independent of elapsed T.
-/

noncomputable section
namespace EulerLean.Patch.MatchingSourcePhysicalMomentGrowthC1

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedDerivativeBounds AdaptedParameterScalar HighMomentInterpolation UniformAdaptedBounds
open AdaptedTimeDerivative MaterialStreamHessian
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
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (Ω : ℝ → ℝ)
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
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤
          C * (η * (1 + spre + t)) ^ 8 := by
  obtain ⟨Rg,hRg,hRgr,hRgell,hRg1,Cg,hCg,hGrowth⟩ :=
    MatchingSourceAdaptedMomentGrowthC1.exists_constants (ι := ι) hr hell hrl hC0 hCinit hCvar
  obtain ⟨Rc,hRc,hRcr,hRcell,Cq,hCq,D,hD,hUsp⟩ :=
    source_uniform_spatial_bounds (ι := ι) (k := 12) hell hr hrl hC0 hC0 (by norm_num)
  let R := min Rg (Rc/2)
  have hR : 0<R := lt_min hRg (half_pos hRc)
  have hRRg : R≤Rg := min_le_left _ _
  have hRRc : R<Rc := (min_le_right _ _).trans_lt (half_lt_self hRc)
  refine ⟨R,hR,hRRg.trans hRgr,hRRg.trans hRgell,hRRg.trans hRg1,
    (Real.exp 1)^24*Cg,by positivity,?_⟩
  intro T hT ε μ μ₀ u X Y hflow htransport h1 hTop hpos hmass hc hμ hu U hU hspeed
    P c a Ω hΩ hε η hη hη1 spre hpre htime hinit24 hs hsep hvar
    A B H hA0 hB0 hH0 hAA0 hΩbound hPC hPSlice hDP hV hG hSlice hdiv hstream hDA hDB hDH
    hAm hBm hHm hWm hBudgetI hBudget
  let θ := fun t : ℝ => ∫ s in 0..t, Ω s
  have hΩi : IntervalIntegrable Ω volume 0 T := hΩ.continuousOn.intervalIntegrable
  have hθ : AbsolutelyContinuousOnInterval θ 0 T :=
    hΩi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hθΩ : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),deriv θ t=Ω t :=
    (IntegratedGronwall.ae_hasDerivAt_primitive hT.le hΩi).mono fun _ ht => ht.deriv
  have hsG (t : ℝ) (ht : t∈Icc (0:ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume:Measure Plane),x∉Metric.closedBall (centers μ i t) Rg → μ i t x=0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRRg hin))
  have hGrowthActual := hGrowth hT ε μ μ₀ hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed
    P c a θ Ω hθ hθΩ hΩ hε hη hη1 hpre htime hinit24 hsG hsep hvar
    A B H hA0 hB0 hH0 hAA0 hΩbound hPC hPSlice hDP hV hG hSlice hdiv hstream hDA hDB hDH
    hAm hBm hHm hWm hBudgetI hBudget
  intro i t ht
  let b := centers μ
  let α := parameterPath b θ Ω
  let ν := CenteredRotatingDensity.density (μ i t) (b i t) (θ t)
  let S := regularPointStream ε (fun j => b j t) i (fun x => P (t,x))
  let F := adaptedPower S (b i t) (θ t) (ε i) (Ω t) 12
  have hp := IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hνTop : MemLp ν ⊤ volume :=
    (CenteredRotatingDensity.memLp_density_iff _ _ _ _).mpr hp.2.1
  have hνpos : ∀ᵐ y ∂(volume:Measure Plane),0≤ν y :=
    (CenteredRotatingDensity.coordinates_measurePreserving (b i t) (θ t)).quasiMeasurePreserving.ae hp.2.2.1
  have hνs := CenteredRotatingDensity.ae_support_closedBall (hs t ht i) (θ t)
  have hsRc : ∀ᵐ y ∂(volume:Measure Plane),y∉Metric.ball (0:Plane) Rc → ν y=0 := by
    filter_upwards [hνs] with y hy
    exact fun hn => hy (fun hin => hn (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hin).trans_lt hRRc)))
  have hΨ2 (x : Plane) (_hx : ‖x-b i t‖<2*r) : ContDiffAt ℝ 2 (fun z => P (t,z)) x :=
    (hPSlice t).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have hΨH (x : Plane) (hx : ‖x-b i t‖<2*r) :
      ‖secondDerivative (fun z => P (t,z)) x‖≤C0 := by
    have hxB : x∈Metric.ball (b i t) (2*r) := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hx
    have hx3 : x∈Metric.ball (b i t) (3*r) := Metric.ball_subset_ball (by linarith) hxB
    have hv := (hSlice i t ht).contDiffAt (Metric.isOpen_ball.mem_nhds hx3)
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball
      (fun x hx => hstream i t ht x (Metric.ball_subset_ball (by linarith) hx)) hxB
      (hv.differentiableAt (by simp))]
    exact (hDA t ht i x hx).trans (hAA0 t ht)
  have hqc : ContinuousOn (correction S (b i t) (θ t) (ε i) (Ω t))
      (Metric.closedBall (0:Plane) Rc) := by
    intro y hy
    have hyn : ‖y‖<r :=
      (show ‖y‖≤Rc by simpa only [Metric.mem_closedBall,dist_zero_right] using hy).trans_lt
        (hRcr.trans_lt (half_lt_self hr))
    exact (uniform_correction_bounds (centers:=fun j => b j t) (Ψ:=fun x => P (t,x))
      (A0:=C0) (Ω0:=C0) hell hr hrl hε i (hsep t ht i) hΨ2 hΨH
      (θ t) (Ω t) (hΩbound t ht) y hyn).1.continuousAt.continuousWithinAt
  have hcomparison (y : Plane) (hy : ‖y‖<Rc) :
      ‖y‖≤Real.exp 1*radius S (b i t) (θ t) (ε i) (Ω t) y := by
    have hh := (hUsp ε (fun j => b j t) i (fun x => P (t,x)) (θ t) (Ω t)
      hε (hsep t ht i) hΨ2 hΨH (hΩbound t ht) y hy).2.2.2.1
    have he : Real.exp 1*Real.exp (-1)=1 := by rw [←Real.exp_add];norm_num
    calc
      _ = Real.exp 1*(Real.exp (-1)*‖y‖) := by rw [←mul_assoc,he,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le
  have hcomp := moment_twentyFour_le_adapted hνTop hνpos (Real.exp_pos 1).le hsRc hqc hcomparison
  have hback := (CenteredRotatingDensity.coordinates_symm_measurePreserving
    (b i t) (θ t)).integrable_comp_of_integrable hcomp.1
  have hbackEq (x : Plane) :
      ν ((CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x)*
        F ((CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x)=
          μ i t x*scalar ε i P (α t,x) := by
    simp only [ν,CenteredRotatingDensity.density,Homeomorph.apply_symm_apply]
    rw [AdaptedMomentTransport.coordinates_symm_eq_inverseRotation]
    rfl
  have hphysical : Integrable (fun x:Plane => μ i t x*scalar ε i P (α t,x)) volume :=
    hback.congr (Eventually.of_forall hbackEq)
  have heq := (AdaptedMomentTransport.moment_eq_rotated_adapted ε (μ i) b θ Ω i P t hphysical).2
  have hrad := (CenteredRotatingDensity.radialMoment_eq_centered hp.2.1 (hs t ht i)
    (b i t) (θ t) 24).2
  have hphyscomp : (∫x:Plane,μ i t x*‖x-b i t‖^24)≤
      (Real.exp 1)^24*ParameterScalarTransport.moment (scalar ε i P) α (μ i) t := by
    rw [heq,←hrad]
    exact hcomp.2.2
  have hraw : Integrable (fun x:Plane => μ i t x*‖x-b i t‖^24) volume :=
    CenteredDensityEstimate.integrable_weighted hp.2.1 (hs t ht i)
      (((continuous_id.sub continuous_const).norm.pow 24).continuousOn)
  refine ⟨hraw,integral_nonneg_of_ae (hp.2.2.1.mono fun x hx => mul_nonneg hx (by positivity)),?_⟩
  exact hphyscomp.trans ((mul_le_mul_of_nonneg_left (hGrowthActual i t ht) (by positivity)).trans_eq (by ring))

end EulerLean.Patch.MatchingSourcePhysicalMomentGrowthC1
