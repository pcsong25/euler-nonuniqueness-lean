import EulerLean.Patch.VarianceConcentrationThreshold
import EulerLean.Patch.MatchingRigidEnergyTransportC1
import EulerLean.Euler.ConvectionIntegration

/-!
# Source quadratic variance concentration from interior C1 field data

Source: the initial numerical hypothesis in (3.12), PDF p.24, and the
absorption argument following the positive rigid correction (7.4), p.77.
ONE small-core threshold is fixed before every physical interval, scale,
density and history; the original normalized bound constant is retained.

Actual SAME-flow transport first gives all current norms, masses,
positivity and the preserved disk height. Genuine spatial matching to
smooth slices of the SAME prescribed P derives endpoint spatial
regularity and its actual Hessian bound. No endpoint time jet is used.
The actual C1 field/Jacobian and full independent frozen/receiving
material bound are needed ONLY in the open physical interval.

The genuine rigid energy producer is called ONCE to derive closed AC,
the radial AE jet and its source bound from the actual source budget.
Static energy/deficit absorption and the unchanged scalar Gronwall proof
then establish the original energy/deficit estimate and variance bound.
No energy law, current-density certificate, concentration estimate,
prescribed-potential time jet, endpoint material bound, or elapsed-time
eta guard is an input. The cutoff stream may retain its genuine curl;
this is a conditional stopped-family estimate, not an Euler constructor.
-/

noncomputable section
namespace EulerLean.Patch.MatchingSourceVarianceConcentrationC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open scoped ENNReal Topology

private theorem spatialDifferentiable_of_matching {P : Plane → ℝ} {V : Plane → Plane}
    {s : Set Plane} (hs : IsOpen s) (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hmatch : ∀ x ∈ s, perp (gradient P x) = V x) : DifferentiableOn ℝ V s := by
  intro x hx
  have he : V =ᶠ[𝓝 x] ConvectionIntegration.streamTest P := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact (hmatch y hy).symm
  exact (((ConvectionIntegration.contDiff_streamTest hP).differentiable (by simp)) x
    |>.congr_of_eventuallyEq he).differentiableWithinAt

private theorem hessian_bound {ι : Type*} (μ : ι → Plane → ℝ)
    {P : Plane → ℝ} {V : Plane → Plane} {r A : ℝ}
    (hV : ∀ i, DifferentiableOn ℝ V (Metric.ball (center (μ i)) (2 * r)))
    (hmatch : ∀ i x, x ∈ Metric.ball (center (μ i)) (2 * r) →
      perp (gradient P x) = V x)
    (hA : ∀ i x, x ∈ Metric.ball (center (μ i)) (2 * r) → ‖fderiv ℝ V x‖ ≤ A) :
    ∀ i x, ‖x - center (μ i)‖ < 2 * r →
      ‖AdaptedDerivativeBounds.secondDerivative P x‖ ≤ A := by
  intro i x hx
  have hxb : x ∈ Metric.ball (center (μ i)) (2 * r) :=
    by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  rw [VarianceConcentration.norm_secondDerivative_slice_of_stream
    (P := fun p : ℝ × Plane => P p.2) (t := 0) Metric.isOpen_ball (hmatch i)
      hxb ((hV i).differentiableAt (Metric.isOpen_ball.mem_nhds hxb))]
  exact hA i x hxb

/-- Spatial matching alone supplies the original static coercivity;
no prescribed-potential time derivative is involved. -/
private theorem static_comparison_at {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) (V : Plane → Plane)
    {r ell A C0 Ω : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hε : ∀ i, ε i ^ 2 = 1)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hTop : ∀ i, MemLp (μ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center (μ i)) r → μ i x = 0)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖center (μ i) - center (μ j)‖)
    (hP : ContDiff ℝ 2 P)
    (hV : ∀ i, DifferentiableOn ℝ V (Metric.ball (center (μ i)) (2 * r)))
    (hmatch : ∀ i x, x ∈ Metric.ball (center (μ i)) (2 * r) → perp (gradient P x) = V x)
    (hA : ∀ i x, x ∈ Metric.ball (center (μ i)) (2 * r) → ‖fderiv ℝ V x‖ ≤ A)
    (hA0 : 0 ≤ A) (hsup : A + |Ω| ≤ C0) :
    |CorrectedEnergyAbsorption.rigidEnergy η ε μ P Ω + (∑ i, deficit η (μ i)) / 2| ≤
      VarianceConcentration.stabilityConstant (Fintype.card ι) ell C0 * ∑ i, variance (μ i) := by
  have hI0 : 0 ≤ ∑ i, variance (μ i) := Finset.sum_nonneg fun i _ =>
    integral_nonneg_of_ae ((hpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hstatic := CorrectedEnergyAbsorption.rigidEnergy_bound η ε μ P Ω hε h1 hTop hpos hmass
    hεsum hr hell hrl hs hsep (fun _ x _ => hP.contDiffAt) (hessian_bound μ hV hmatch hA)
  have hcoef : 16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2 ≤
      VarianceConcentration.stabilityConstant (Fintype.card ι) ell C0 := by
    dsimp only [VarianceConcentration.stabilityConstant]
    linarith [abs_nonneg Ω]
  have hstatic' :
      |CorrectedEnergyAbsorption.rigidEnergy η ε μ P Ω + (∑ i, deficit η (μ i)) / 2| ≤
        (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2) * ∑ i, variance (μ i) := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hstatic
  exact hstatic'.trans (mul_le_mul_of_nonneg_right hcoef hI0)

/-- The source numerical initial variance/deficit hypothesis controls the
SAME actual initial rigid energy using only spatial matching. -/
private theorem initial_bound_at {ι : Type*} [Fintype ι] [LinearOrder ι]
    {η : ℝ} (hη : 0 < η) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) (V : Plane → Plane)
    {r ell A C0 Ω Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit)
    (hε : ∀ i, ε i ^ 2 = 1)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hTop : ∀ i, MemLp (μ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center (μ i)) r → μ i x = 0)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖center (μ i) - center (μ j)‖)
    (hP : ContDiff ℝ 2 P)
    (hV : ∀ i, DifferentiableOn ℝ V (Metric.ball (center (μ i)) (2 * r)))
    (hmatch : ∀ i x, x ∈ Metric.ball (center (μ i)) (2 * r) → perp (gradient P x) = V x)
    (hA : ∀ i x, x ∈ Metric.ball (center (μ i)) (2 * r) → ‖fderiv ℝ V x‖ ≤ A)
    (_hA0 : 0 ≤ A) (hsup : A + |Ω| ≤ C0)
    (hinit : ∀ i, variance (μ i) + deficit η (μ i) ≤ Cinit * η ^ 2) :
    |CorrectedEnergyAbsorption.rigidEnergy η ε μ P Ω| ≤
      ((VarianceConcentration.stabilityConstant (Fintype.card ι) ell C0 + 1 / 2) *
        (Fintype.card ι) * Cinit) * η ^ 2 := by
  have hh := InitialClusterEnergy.general_initial_energy_bound hη ε μ P Ω Cinit hε h1 hTop hpos
    hheight hmass hεsum hr hell hrl hs hsep (fun _ x _ => hP.contDiffAt)
    (hessian_bound μ hV hmatch hA) hinit
  have hC : 0 ≤ VarianceConcentration.stabilityConstant (Fintype.card ι) ell C0 := by
    dsimp only [VarianceConcentration.stabilityConstant]
    positivity
  have hcoef : max 0 (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2) ≤
      VarianceConcentration.stabilityConstant (Fintype.card ι) ell C0 := by
    apply max_le hC
    dsimp only [VarianceConcentration.stabilityConstant]
    linarith [abs_nonneg Ω]
  have hadd : max 0 (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2) + 1 / 2 ≤
      VarianceConcentration.stabilityConstant (Fintype.card ι) ell C0 + 1 / 2 := by linarith
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hadd
      (Nat.cast_nonneg _)) hCinit) (sq_nonneg η))

/-- One core threshold precedes every physical interval, density and
history. The SAME actual source budget derives the original rigid law;
static absorption then proves quadratic variance and deficit control. -/
theorem exists_core_threshold {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ η₀ < r ∧
      ∀ {η T R : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (_hR : 0 < R) (_hRr : R < r)
      (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
      (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
      {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
      (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
      (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
      (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
      (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
      (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
      (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
      (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
      (_hu : AEStronglyMeasurable (Function.uncurry u)
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
      {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
      (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (ClusterCorrectedTransport.centers μ i t) R → μ i t x = 0)
      (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j →
        ell ≤ ‖ClusterCorrectedTransport.centers μ i t - ClusterCorrectedTransport.centers μ j t‖)
      (P : ℝ × Plane → ℝ) (_hP : Continuous P)
      (_hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x)))
      (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧
          p.2 ∈ Metric.ball (ClusterCorrectedTransport.centers μ i p.1) (3 * r)})
      (_hG : ∀ i, ContDiffOn ℝ 1
        (MaterialStreamHessian.spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
        {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧
          p.2 ∈ Metric.ball (ClusterCorrectedTransport.centers μ i p.1) (3 * r)})
      (_hSlice : ∀ i t, t ∈ Ioo (0 : ℝ) T → ContDiffOn ℝ (⊤ : ℕ∞)
        (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (ClusterCorrectedTransport.centers μ i t) (3 * r)))
      (_hdiv : ∀ i t, t ∈ Ioo (0 : ℝ) T →
        ∀ x ∈ Metric.ball (ClusterCorrectedTransport.centers μ i t) (3 * r),
          LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0)
      (_hmatch : ∀ i t, t ∈ Icc (0 : ℝ) T →
        ∀ x ∈ Metric.ball (ClusterCorrectedTransport.centers μ i t) (3 * r),
          perp (gradient (fun z => P (t, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x)
      (A B H : ℝ → ℝ) (c a : ℝ → Plane) {Ω : ℝ → ℝ}
      (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
      (_hAm : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
      (_hBm : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
      (_hHm : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
      (_hWm : AEStronglyMeasurable
        (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ))
        ((volume : Measure ℝ).restrict (Icc 0 T)))
      (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
      (_hH0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t)
      (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t + |Ω t| ≤ C0)
      (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
        ‖x - ClusterCorrectedTransport.centers μ i t‖ < 2 * r →
          ‖MaterialStreamHessian.spatialJacobian
            (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A t)
      (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x,
        ‖x - ClusterCorrectedTransport.centers μ j t‖ < 2 * r →
          ‖MaterialStreamHessian.materialJacobian
            (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PrescribedExteriorTransport.sourcePointVelocity ε (ClusterCorrectedTransport.centers μ)
              (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t, x)‖ ≤ B t)
      (_hbudgeti : Integrable (RotationCost.budget A B H
        (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω)
        ((volume : Measure ℝ).restrict (Icc 0 T)))
      (_hbudget : (∫ t in 0..T, RotationCost.budget A B H
        (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω t) ≤ C0),
      ∀ t ∈ Icc (0 : ℝ) T,
        (∑ i, (variance (μ i t) + deficit η (μ i t))) +
            |RigidClusterEnergyTransport.energy η ε μ P Ω t| ≤
          VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
        (∑ i, variance (μ i t)) ≤
          VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 ∧
        ∀ i, 0 ≤ deficit η (μ i t) := by
  obtain ⟨η₀, hη₀, hη01, hη0r, hsmall⟩ :=
    VarianceConcentrationThreshold.exists_threshold hr (Fintype.card ι) ell C0
  refine ⟨η₀, hη₀, hη01, hη0r, ?_⟩
  intro η T R hη hηη hT hR hRr ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hμ hu U hU hspeed hs hsep P hP hPSlice
    hV hG hSlice hdiv hmatch A B H c a Ω hΩ hAm hBm hHm hWm hA0 hB0 hH0 hsup hDA hDB hbudgeti hbudget
  let m : ℝ := Fintype.card ι
  let C := VarianceConcentration.stabilityConstant m ell C0
  let G := VarianceConcentration.rateConstant m ell
  let Kb := (1 + C0) * C0
  let N := (C + 1 / 2) * m * Cinit
  let I (t : ℝ) := ∑ i, variance (μ i t)
  let D (t : ℝ) := ∑ i, deficit η (μ i t)
  let Q := RigidClusterEnergyTransport.energy η ε μ P Ω
  let q := RigidEnergyRateEstimateC1.radialSourceRate ε μ u P c a Ω
  let W (t : ℝ) : ℝ := RigidEnergyRateEstimate.defectBound ε μ P c a Ω t
  let k := RotationCost.cost A B W Ω
  let e := 4 * r ^ 2 / Real.log (r / η)
  have hηr : η < r := hηη.trans hη0r
  have hrl8 : r ≤ ell / 8 := hrl.trans (by linarith)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp [C, VarianceConcentration.stabilityConstant]; positivity
  have hG0 : 0 ≤ G := by dsimp [G, VarianceConcentration.rateConstant]; positivity
  have hKb : 0 ≤ Kb := mul_nonneg (by linarith) hC0
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (by linarith) hm) hCinit
  have he0 : 0 ≤ e := (hsmall η hη hηη).1
  have he1 : e ≤ 1 := (hsmall η hη hηη).2.1
  have heSmall : 2 * C * e ≤ 1 / 2 := (hsmall η hη hηη).2.2
  have hzero (i : ι) : μ i 0 =ᵐ[volume] μ₀ i := by
    filter_upwards [hflow.trajectories, htransport i 0 ⟨le_rfl, hT.le⟩] with x hx hh
    rwa [hx.2.1] at hh
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hheight' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), μ i t x ≤ (Real.pi * η ^ 2)⁻¹ := by
    have heq := ((hflow.inverse_at t ht).transport_iff (μ i t) (μ₀ i)).mp (htransport i t ht)
    filter_upwards [heq, (hflow.inverse_at t ht).inverse_measurePreserving.quasiMeasurePreserving.ae
      (hheight i)] with x hx hh
    rw [hx]
    exact hh
  have hsr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.ball (ClusterCorrectedTransport.centers μ i t) r → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hin).trans_lt hRr)))
  have hI0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ I t :=
    Finset.sum_nonneg fun i _ => integral_nonneg_of_ae
      ((hp t ht i).2.2.1.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hD0' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : 0 ≤ deficit η (μ i t) :=
    BallRearrangement.deficit_nonneg hη (hp t ht i).1 (hp t ht i).2.2.1 (hheight' t ht i)
      (hp t ht i).2.2.2 (LogarithmicTaylor.ae_support_origin (hsr t ht i))
  have hD0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ D t :=
    Finset.sum_nonneg fun i _ => hD0' t ht i
  have hmatch2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : x ∈ Metric.ball (center (μ i t)) (2 * r)) :
      perp (gradient (fun z => P (t, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x :=
    hmatch i t ht x (Metric.ball_subset_ball (by linarith) hx)
  have hDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      DifferentiableOn ℝ (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (center (μ i t)) (2 * r)) :=
    spatialDifferentiable_of_matching Metric.isOpen_ball (hPSlice t) (hmatch2 t ht i)
  have hAcap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : x ∈ Metric.ball (center (μ i t)) (2 * r)) :
      ‖fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x‖ ≤ A t :=
    hDA t ht i x (by simpa only [Metric.mem_ball, dist_eq_norm, ClusterCorrectedTransport.centers] using hx)
  have hstatic (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |Q t + D t / 2| ≤ C * I t := by
    simpa only [Q, D, C, I, m, RigidClusterEnergyTransport.energy,
      RigidClusterEnergyTransport.signedVariance, ClusterCorrectedTransport.energy,
      CorrectedEnergyAbsorption.rigidEnergy] using
      static_comparison_at η ε (fun i => μ i t) (fun x => P (t, x))
        (ClusterVarianceDynamics.exteriorField ε μ u t) hr hell hrl8 hε
        (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.1) (fun i => (hp t ht i).2.2.1)
        (fun i => (hp t ht i).2.2.2) hεsum (hsr t ht) (hsep t ht)
        ((hPSlice t).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) (hDiff t ht) (hmatch2 t ht) (hAcap t ht) (hA0 t ht) (hsup t ht)
  have hvariance (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : I t ≤ 2 * m * η ^ 2 + e * D t := by
    simpa only [I, D, e, m, mul_assoc, mul_comm, mul_left_comm] using
      VarianceDeficit.sum_variance_le_source hη hηr (fun i => μ i t)
        (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.2.1) (hheight' t ht)
        (fun i => (hp t ht i).2.2.2) (hsr t ht)
  have hΩb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |Ω t| ≤ C0 := by linarith [hsup t ht, hA0 t ht]
  have hεabs (i : ι) : |ε i| = 1 := by
    have hh : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  have hLaw := MatchingRigidEnergyTransportC1.energy_transport hT η ε μ μ₀ hflow htransport
    h1 hTop hpos hmass hc hεabs hεsum hμ hu hU hspeed hr hRr hell hrl8 hs hsep hP hPSlice
    hV hG hSlice hdiv (fun i t ht => hmatch i t (Ioo_subset_Icc_self ht)) c a hΩ A B H hC0
    hAm hBm hHm hWm hA0 hB0 hH0 hΩb (fun t ht => hDA t (Ioo_subset_Icc_self ht)) hDB hbudgeti hbudget
  have hAE_A : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hA0 t ht
  have hAE_B : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ B t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hB0 t ht
  have hCost := RotationCost.cost_integrable_and_integral_bound hT.le hΩ hC0 hAm hBm hHm hWm
    hAE_A hAE_B hH0 (Eventually.of_forall fun t =>
      (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg) hbudgeti hΩb hbudget
  have hinit' (i : ι) : variance (μ i 0) + deficit η (μ i 0) ≤ Cinit * η ^ 2 := by
    rw [(VarianceConcentration.variance_deficit_congr (hzero i) η).1,
      (VarianceConcentration.variance_deficit_congr (hzero i) η).2]
    exact hinit i
  have hQ0 : |Q 0| ≤ N * η ^ 2 := by
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    simpa only [Q, N, C, m, RigidClusterEnergyTransport.energy,
      RigidClusterEnergyTransport.signedVariance, ClusterCorrectedTransport.energy,
      CorrectedEnergyAbsorption.rigidEnergy] using
      initial_bound_at hη ε (fun i => μ i 0) (fun x => P (0, x))
        (ClusterVarianceDynamics.exteriorField ε μ u 0) hr hell hrl8 hC0 hCinit hε
        (fun i => (hp 0 ht0 i).1) (fun i => (hp 0 ht0 i).2.1) (fun i => (hp 0 ht0 i).2.2.1)
        (hheight' 0 ht0) (fun i => (hp 0 ht0 i).2.2.2) hεsum (hsr 0 ht0) (hsep 0 ht0)
        ((hPSlice 0).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) (hDiff 0 ht0) (hmatch2 0 ht0) (hAcap 0 ht0)
        (hA0 0 ht0) (hsup 0 ht0) hinit'
  have hclosed := VarianceDeficitClosure.closure hT.le hLaw.1.2.1 hLaw.1.2.2.1 hCost.1 hCost.2.1
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm) hC hG0 hKb hN he0 he1 heSmall hI0 hD0
    hvariance hstatic hLaw.2.1 hQ0 (hCost.2.2 T ⟨hT.le, le_rfl⟩).2
  intro t ht
  have hh := (hclosed.2 t ht).2.2.2.2
  have hFull : (∑ i, (variance (μ i t) + deficit η (μ i t))) + |Q t| ≤
      VarianceConcentration.boundConstant (Fintype.card ι) ell C0 Cinit * η ^ 2 := by
    rw [Finset.sum_add_distrib]
    convert! hh using 1
    dsimp only [I, D, Q, C, G, Kb, N, m, VarianceConcentration.boundConstant]
    ring
  refine ⟨hFull, ?_, hD0' t ht⟩
  have hsum : (∑ i, variance (μ i t)) ≤ ∑ i, (variance (μ i t) + deficit η (μ i t)) :=
    Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (hD0' t ht i)
  exact hsum.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hFull)

end EulerLean.Patch.MatchingSourceVarianceConcentrationC1
