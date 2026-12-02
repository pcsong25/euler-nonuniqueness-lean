import EulerLean.Patch.SourceAdaptedMomentGrowth

/-!
# Actual physical moment24 growth without an angle-path premise

Source: (7.8), PDF page 79. One radius, core threshold and constant
precede all transported data. The actual lower adapted-radius bound and
genuine weighted change of coordinates compare the physical moment with
the proved adapted moment. The angle is constructed as the actual
primitive of the AC rotation; no angle path, derivative, radius comparison,
adapted-moment law or growth estimate is assumed. The local original
scalar stream and stopped support are still provided source data.
-/

noncomputable section
namespace EulerLean.Patch.SourcePhysicalMomentGrowth

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open AdaptedRadius AdaptedDerivativeBounds AdaptedParameterScalar HighMomentInterpolation UniformAdaptedBounds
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
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 := by
  obtain ⟨Rg, hRg, hRgr, hRg1, η₀, hη₀, hη01, Cg, hCg, hGrowth⟩ :=
    SourceAdaptedMomentGrowth.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  obtain ⟨Rc, hRc, hRcr, hRcell, Cq, hCq, D, hD, hUsp⟩ :=
    source_uniform_spatial_bounds (ι := ι) (k := 12) hell hr hrl hC0 hC0 (by norm_num)
  let R := min Rg (Rc / 2)
  have hR : 0 < R := lt_min hRg (half_pos hRc)
  have hRRg : R ≤ Rg := min_le_left _ _
  have hRRc : R < Rc := (min_le_right _ _).trans_lt (half_lt_self hRc)
  refine ⟨R, hR, hRRg.trans hRgr, hRRg.trans hRg1, η₀, hη₀, hη01,
    (Real.exp 1) ^ 24 * Cg, by positivity, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ hu U hU hspeed hs hsep
    P J hJ htJ hV hdiv hP hstream A B H c a Ω hΩ hA hB hH hW
    hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  let θ := fun t : ℝ => ∫ s in 0..t, Ω s
  have hΩi : IntervalIntegrable Ω volume 0 T := hΩ.continuousOn.intervalIntegrable
  have hθ : AbsolutelyContinuousOnInterval θ 0 T :=
    hΩi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hθΩ : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), deriv θ t = Ω t :=
    (IntegratedGronwall.ae_hasDerivAt_primitive hT.le hΩi).mono fun _ ht => ht.deriv
  have hsG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) Rg → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall hRRg hin))
  have hG := hGrowth hη hηη hT hpre htime ε μ μ₀ hε hεsum hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hμ hu hU hspeed hsG hsep
    P J hJ htJ hV hdiv hP hstream A B H c a hΩ θ hθ hθΩ hA hB hH hW
    hA0 hB0 hH0 hsup hDA hDB hDH hbudgeti hbudget
  have hεabs (i : ι) : |ε i| = 1 := by
    have hh : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  intro i t ht
  let b := centers μ
  let α := parameterPath b θ Ω
  let ν := CenteredRotatingDensity.density (μ i t) (b i t) (θ t)
  let S := regularPointStream ε (fun j => b j t) i (fun x => P (t, x))
  let F := adaptedPower S (b i t) (θ t) (ε i) (Ω t) 12
  have hp := IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hΩb : |Ω t| ≤ C0 := by linarith [hsup t ht, hA0 t ht]
  have hAb : A t ≤ C0 := by linarith [hsup t ht, abs_nonneg (Ω t)]
  have hνTop : MemLp ν ⊤ volume := (CenteredRotatingDensity.memLp_density_iff _ _ _ _).mpr hp.2.1
  have hνpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν y :=
    (CenteredRotatingDensity.coordinates_measurePreserving (b i t) (θ t)).quasiMeasurePreserving.ae hp.2.2.1
  have hνs := CenteredRotatingDensity.ae_support_closedBall (hs t ht i) (θ t)
  have hsRc : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.ball (0 : Plane) Rc → ν y = 0 := by
    filter_upwards [hνs] with y hy
    exact fun hn => hy (fun hin => hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRRc)))
  have hΨ2 (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (fun z => P (t, z)) x :=
    ((hP t ht i t (htJ t ht i) x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hVS : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
      (Metric.ball (b i t) (2 * r)) :=
    (hV t ht i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htJ t ht i, hx⟩)
  have hΨH (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ‖secondDerivative (fun z => P (t, z)) x‖ ≤ C0 := by
    have hxB : x ∈ Metric.ball (b i t) (2 * r) := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball
      (hstream t ht i t (htJ t ht i)) hxB ((hVS.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).differentiableAt (by simp))]
    exact (hDA t ht i x hxB).trans hAb
  have hqc : ContinuousOn (correction S (b i t) (θ t) (ε i) (Ω t)) (Metric.closedBall (0 : Plane) Rc) := by
    intro y hy
    have hyn : ‖y‖ < r :=
      (show ‖y‖ ≤ Rc by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt
        (hRcr.trans_lt (half_lt_self hr))
    exact (uniform_correction_bounds (centers := fun j => b j t) (Ψ := fun x => P (t, x))
      (A0 := C0) (Ω0 := C0) hell hr hrl hεabs i (hsep t ht i) hΨ2 hΨH (θ t) (Ω t) hΩb y hyn).1.continuousAt.continuousWithinAt
  have hcomparison (y : Plane) (hy : ‖y‖ < Rc) : ‖y‖ ≤ Real.exp 1 * radius S (b i t) (θ t) (ε i) (Ω t) y := by
    have hh := (hUsp ε (fun j => b j t) i (fun x => P (t, x)) (θ t) (Ω t)
      hεabs (hsep t ht i) hΨ2 hΨH hΩb y hy).2.2.2.1
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    calc
      _ = Real.exp 1 * (Real.exp (-1) * ‖y‖) := by rw [← mul_assoc, he, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le
  have hcomp := moment_twentyFour_le_adapted hνTop hνpos (Real.exp_pos 1).le hsRc hqc hcomparison
  have hback := (CenteredRotatingDensity.coordinates_symm_measurePreserving (b i t) (θ t)).integrable_comp_of_integrable hcomp.1
  have hbackEq (x : Plane) :
      ν ((CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x) *
        F ((CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x) = μ i t x * scalar ε i P (α t, x) := by
    simp only [ν, CenteredRotatingDensity.density, Homeomorph.apply_symm_apply]
    rw [AdaptedMomentTransport.coordinates_symm_eq_inverseRotation]
    rfl
  have hphysical : Integrable (fun x : Plane => μ i t x * scalar ε i P (α t, x)) volume :=
    hback.congr (Eventually.of_forall hbackEq)
  have heq := (AdaptedMomentTransport.moment_eq_rotated_adapted ε (μ i) b θ Ω i P t hphysical).2
  have hrad := (CenteredRotatingDensity.radialMoment_eq_centered hp.2.1 (hs t ht i) (b i t) (θ t) 24).2
  have hphyscomp : (∫ x : Plane, μ i t x * ‖x - b i t‖ ^ 24) ≤
      (Real.exp 1) ^ 24 * ParameterScalarTransport.moment (scalar ε i P) α (μ i) t := by
    rw [heq, ← hrad]
    exact hcomp.2.2
  have hraw : Integrable (fun x : Plane => μ i t x * ‖x - b i t‖ ^ 24) volume :=
    CenteredDensityEstimate.integrable_weighted hp.2.1 (hs t ht i)
      (((continuous_id.sub continuous_const).norm.pow 24).continuousOn)
  refine ⟨hraw, integral_nonneg_of_ae (hp.2.2.1.mono fun x hx => mul_nonneg hx (by positivity)), ?_⟩
  exact hphyscomp.trans ((mul_le_mul_of_nonneg_left (hG i t ht) (by positivity)).trans_eq (by ring))

end EulerLean.Patch.SourcePhysicalMomentGrowth
