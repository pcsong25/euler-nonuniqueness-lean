import EulerLean.Patch.SupportRadiusEstimate
import EulerLean.Patch.HighMomentInterpolation

/-!
# The literal source material-radius rate in the actual adapted radius

Source: (7.9), PDF pp.79--80, at a genuine selected physical jet.
Probability interpolation and actual rotation/centering identify the
first and twenty-fourth moments before the previous pointwise estimate
is applied. Actual source radius comparability converts every power of
the Euclidean coordinate to the literal rho. ONE radius and constant
precede all physical parameters, densities, times and core sizes.
The fixed spatial A0 and selected A are distinct: the actual cost
retains |Omega|*A, never substitutes |Omega|*A0.

The supplied actual variance and physical moment bounds are the separate
concentration/(7.8) conclusions. No first-moment estimate, radius
comparability, material-radius ODE or future support bound is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SupportRadiusSourceRate

open Set Filter MeasureTheory Euler TransportMoment AdaptedRadius AdaptedDerivativeBounds
  AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate MaterialStreamHessian
  RadialSelfMomentKernel HighMomentInterpolation
open scoped ENNReal Topology

private theorem inverse_power_comparison {x z ρ e : ℝ} (hx : 0 ≤ x) (hz : 0 < z)
    (hρ : 0 < ρ) (hcomp : ρ ≤ e * z) (n : ℕ) :
    x / z ^ n ≤ e ^ n * x / ρ ^ n := by
  apply (div_le_div_iff₀ (pow_pos hz n) (pow_pos hρ n)).mpr
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hcomp n) hx
  exact hh.trans_eq (by rw [mul_pow]; ring)

private theorem rate_conversion {Q C0 Cvar Cm η elapsed H k z ρ M1 M24 E : ℝ}
    (hC0 : 0 < C0) (hη : 0 < η) (he : 0 ≤ elapsed)
    (hH : 0 ≤ H) (hk : 0 ≤ k) (hz : 0 < z) (hρ : 0 < ρ)
    (hupper : ρ ≤ Real.exp 1 * z) (hlower : Real.exp (-1) * z ≤ ρ)
    (hM1 : M1 ≤ Real.sqrt Cvar * η)
    (hM24 : M24 ≤ Real.sqrt Cm * η ^ 4 * (1 + elapsed) ^ 4)
    (hE : E ≤ C0 * η ^ 2 * (1 + H))
    (hQ : Q ≤ C0 * (M1 / z ^ 2 + η⁻¹ * M24 / z ^ 12 + E + k * z ^ 3)) :
    Q ≤ (C0 * (1 + Real.sqrt Cvar * (Real.exp 1) ^ 2 + Real.sqrt Cm * (Real.exp 1) ^ 12 + C0 +
      (Real.exp 1) ^ 3)) *
      (η / ρ ^ 2 + η ^ 3 * (1 + elapsed) ^ 4 / ρ ^ 12 + η ^ 2 * (1 + H) + k * ρ ^ 3) := by
  let e := Real.exp 1
  let S := 1 + Real.sqrt Cvar * e ^ 2 + Real.sqrt Cm * e ^ 12 + C0 + e ^ 3
  have he0 : 0 ≤ e := Real.exp_nonneg _
  have hA0 : 0 ≤ Real.sqrt Cvar * e ^ 2 := by positivity
  have hB0 : 0 ≤ Real.sqrt Cm * e ^ 12 := by positivity
  have hD0 : 0 ≤ e ^ 3 := by positivity
  have hA : Real.sqrt Cvar * e ^ 2 ≤ S := by dsimp only [S]; linarith only [hB0, hD0, hC0]
  have hB : Real.sqrt Cm * e ^ 12 ≤ S := by dsimp only [S]; linarith only [hA0, hD0, hC0]
  have hC : C0 ≤ S := by dsimp only [S]; linarith only [hA0, hB0, hD0]
  have hD : e ^ 3 ≤ S := by dsimp only [S]; linarith only [hA0, hB0, hC0]
  have hfirst : M1 / z ^ 2 ≤ (Real.sqrt Cvar * e ^ 2) * (η / ρ ^ 2) := by
    calc
      _ ≤ (Real.sqrt Cvar * η) / z ^ 2 := div_le_div_of_nonneg_right hM1 (sq_nonneg z)
      _ ≤ e ^ 2 * (Real.sqrt Cvar * η) / ρ ^ 2 :=
        inverse_power_comparison (by positivity) hz hρ hupper 2
      _ = _ := by ring
  have htail : η⁻¹ * M24 / z ^ 12 ≤ (Real.sqrt Cm * e ^ 12) * (η ^ 3 * (1 + elapsed) ^ 4 / ρ ^ 12) := by
    calc
      _ ≤ (η⁻¹ * (Real.sqrt Cm * η ^ 4 * (1 + elapsed) ^ 4)) / z ^ 12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM24 (inv_nonneg.mpr hη.le)) (by positivity)
      _ ≤ e ^ 12 * (η⁻¹ * (Real.sqrt Cm * η ^ 4 * (1 + elapsed) ^ 4)) / ρ ^ 12 :=
        inverse_power_comparison (by positivity) hz hρ hupper 12
      _ = _ := by field_simp
  have hcoord : z ≤ e * ρ := by
    have hh := mul_le_mul_of_nonneg_left hlower (Real.exp_nonneg 1)
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    simpa only [← mul_assoc, hexp, one_mul] using hh
  have hcubic : k * z ^ 3 ≤ e ^ 3 * (k * ρ ^ 3) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hcoord 3) hk).trans_eq (by rw [mul_pow]; ring)
  have hX : 0 ≤ η / ρ ^ 2 := by positivity
  have hY : 0 ≤ η ^ 3 * (1 + elapsed) ^ 4 / ρ ^ 12 := by positivity
  have hZ : 0 ≤ η ^ 2 * (1 + H) := by positivity
  have hW : 0 ≤ k * ρ ^ 3 := by positivity
  have hinner : M1 / z ^ 2 + η⁻¹ * M24 / z ^ 12 + E + k * z ^ 3 ≤
      S * (η / ρ ^ 2 + η ^ 3 * (1 + elapsed) ^ 4 / ρ ^ 12 + η ^ 2 * (1 + H) + k * ρ ^ 3) := by
    nlinarith only [hfirst, htail, hE, hcubic, mul_le_mul_of_nonneg_right hA hX,
      mul_le_mul_of_nonneg_right hB hY, mul_le_mul_of_nonneg_right hC hZ, mul_le_mul_of_nonneg_right hD hW]
  exact hQ.trans ((mul_le_mul_of_nonneg_left hinner hC0.le).trans_eq (by dsimp only [S, e]; ring))

/-- Exact (7.9) pointwise rate with literal rho, actual physical moments
and selected source jets. Contact rho>=exp(1)*eta DERIVES eta<=|y|. -/
theorem source_uniform_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 Cvar Cm : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) (hCvar : 0 ≤ Cvar) (hCm : 0 ≤ Cm) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C > 0,
      ∀ (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (Ψ : ℝ × Plane → ℝ)
        (c vframe : ℝ → Plane) (θ Ω : ℝ → ℝ) (t : ℝ),
        (∀ j, |ε j| = 1) →
        (∀ j, MemLp (μ j t) 1 volume) → (∀ j, MemLp (μ j t) ⊤ volume) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x) → (∀ j, (∫ x : Plane, μ j t x) = 1) →
        AEStronglyMeasurable (u t) volume → ∀ U : ℝ, (∀ x : Plane, ‖u t x‖ ≤ U) →
        ∀ η elapsed A B H : ℝ, 0 < η → 0 ≤ elapsed → 0 ≤ A → A ≤ A0 → 0 ≤ B → 0 ≤ H → |Ω t| ≤ Ω0 →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0) →
        (∀ i j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖) →
        (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2 →
        (∀ j, (∫ x : Plane, μ j t x * ‖x - centroid (μ j) t‖ ^ 24) ≤ Cm * (η * (1 + elapsed)) ^ 8) →
        (∀ j, HasDerivAt (centroid (μ j)) (centroidRate (μ j) u t) t) →
        HasDerivAt θ (Ω t) t → HasDerivAt Ω (deriv Ω t) t →
        ∀ I : ι → Set ℝ, (∀ j, IsOpen (I j)) → (∀ j, t ∈ I j) →
        (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          (I j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r), ContDiffAt ℝ 3 Ψ (s, x)) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
          perp (gradient (fun z : Plane => Ψ (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x) →
        (∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A) →
        (∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) Ψ t j) (t, x)‖ ≤ B) →
        (∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H) →
        ∀ (i : ι) (y : Plane),
        (∀ᵐ x ∂(volume : Measure Plane), μ i t x ≤ (Real.pi * η ^ 2)⁻¹) →
        let a := parameterPath (fun j => centroid (μ j)) θ Ω
        let ρ := physicalRadius ε i Ψ (a t, framePoint i (a t) y)
        Real.exp 1 * η ≤ ρ → ‖y‖ < R →
        let k := ActualAdaptedTimeCost.cost η A B H
          (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t) (Ω t) (deriv Ω t)
        ContDiffAt ℝ 1 (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) ∧
          |fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y)
            (deriv a t, u t (framePoint i (a t) y))| ≤
            C * (η / ρ ^ 2 + η ^ 3 * (1 + elapsed) ^ 4 / ρ ^ 12 + η ^ 2 * (1 + H) + k * ρ ^ 3) := by
  obtain ⟨Re, hRe, hRer, hReell, C0, hC0, hEst⟩ :=
    SupportRadiusEstimate.source_uniform_bound (ι := ι) hell hr hrl hA0 hΩ0 hCvar
  obtain ⟨Rc, hRc, _, _, Cq, hCq, D, hD, hComp⟩ :=
    UniformAdaptedBounds.source_uniform_spatial_bounds (ι := ι) (k := 12) hell hr hrl hA0 hΩ0 (by norm_num)
  let R := min Re Rc
  let C := C0 * (1 + Real.sqrt Cvar * (Real.exp 1) ^ 2 + Real.sqrt Cm * (Real.exp 1) ^ 12 + C0 + (Real.exp 1) ^ 3)
  refine ⟨R, lt_min hRe hRc, (min_le_left _ _).trans hRer, (min_le_left _ _).trans hReell,
    C, by dsimp only [C]; positivity, ?_⟩
  intro ε μ u Ψ c vframe θ Ω t hε h1 hTop hpos hmass hu U hspeed η elapsed A B H hη he hAsel hAle hB hH hΩbound
    hs hsep hvar hm24 hbJet hθ hΩ I hI htI hV hΨ hstream hA hMat hHess i y hheight
  dsimp only
  intro hcontact hy
  let b := fun j => centroid (μ j)
  let a := parameterPath b θ Ω
  let S := regularPointStream ε (fun j => b j t) i (fun x => Ψ (t, x))
  let ρ := physicalRadius ε i Ψ (a t, framePoint i (a t) y)
  let ν := CenteredRotatingDensity.density (μ i t) (b i t) (θ t)
  let k := ActualAdaptedTimeCost.cost η A B H
    (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t) (Ω t) (deriv Ω t)
  have hyRe : ‖y‖ < Re := hy.trans_le (min_le_left _ _)
  have hyRc : ‖y‖ < Rc := hy.trans_le (min_le_right _ _)
  have hΨ2 (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (fun z => Ψ (t, z)) x :=
    ((hΨ i t (htI i) x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hVs : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
      (Metric.ball (b i t) (2 * r)) :=
    (hV i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htI i, hx⟩)
  have hΨH (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ‖secondDerivative (fun z => Ψ (t, z)) x‖ ≤ A0 := by
    have hxB : x ∈ Metric.ball (b i t) (2 * r) := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball (hstream i t (htI i)) hxB
      ((hVs.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).differentiableAt (by simp))]
    exact (hA i x hx).trans hAle
  have hc := hComp ε (fun j => b j t) i (fun x => Ψ (t, x)) (θ t) (Ω t)
    hε (hsep i) hΨ2 hΨH hΩbound y hyRc
  have hρeq : ρ = radius S (b i t) (θ t) (ε i) (Ω t) y :=
    physicalRadius_framePoint ε i Ψ (a t) y
  have hupper : ρ ≤ Real.exp 1 * ‖y‖ := by rw [hρeq]; exact hc.2.2.2.2.1
  have hlower : Real.exp (-1) * ‖y‖ ≤ ρ := by rw [hρeq]; exact hc.2.2.2.1
  have hηy : η ≤ ‖y‖ := le_of_mul_le_mul_left (hcontact.trans hupper) (Real.exp_pos 1)
  have hy0 : 0 < ‖y‖ := hη.trans_le hηy
  have hρ : 0 < ρ := (mul_pos (Real.exp_pos 1) hη).trans_le hcontact
  have hbound := hEst ε μ u Ψ c vframe θ Ω t hε h1 hTop hpos hmass hu U hspeed η A B H hη hAsel hAle hB hH hΩbound
    hs hsep hvar hbJet hθ hΩ I hI htI hV hΨ hstream hA hMat hHess i y hheight hηy hyRe
  have hscl (j : ι) : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b j t) r → μ j t x = 0 := by
    filter_upwards [hs j] with x hx
    exact fun hn => hx (fun hh => hn (Metric.ball_subset_closedBall hh))
  have hν1 := (CenteredRotatingDensity.memLp_density_iff (μ i t) (b i t) (θ t) 1).mpr (h1 i)
  have hνTop := (CenteredRotatingDensity.memLp_density_iff (μ i t) (b i t) (θ t) ⊤).mpr (hTop i)
  have hνpos := (CenteredRotatingDensity.coordinates_measurePreserving (b i t) (θ t)).quasiMeasurePreserving.ae (hpos i)
  have hνmass := (CenteredRotatingDensity.mass_one (h1 i) (hmass i) (b i t) (θ t)).2
  have hνs := CenteredRotatingDensity.ae_support_closedBall (hscl i) (θ t)
  have hI0 (j : ι) : 0 ≤ CorrectedEnergyStatic.variance (μ j t) :=
    integral_nonneg_of_ae ((hpos j).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIi : CorrectedEnergyStatic.variance (μ i t) ≤ Cvar * η ^ 2 :=
    (Finset.single_le_sum (fun j _ => hI0 j) (Finset.mem_univ i)).trans hvar
  have hsecond : radialMoment ν 2 = CorrectedEnergyStatic.variance (μ i t) :=
    (CenteredRotatingDensity.second_moment_eq_variance (hTop i) (hscl i) (θ t)).2
  have hfirst : radialMoment ν 1 ≤ Real.sqrt Cvar * η := by
    calc
      _ ≤ Real.sqrt (radialMoment ν 2) := first_moment_le_sqrt_second hν1 hνTop hνpos hνmass hνs
      _ = Real.sqrt (CorrectedEnergyStatic.variance (μ i t)) := by rw [hsecond]
      _ ≤ Real.sqrt (Cvar * η ^ 2) := Real.sqrt_le_sqrt hIi
      _ = _ := by rw [Real.sqrt_mul hCvar, Real.sqrt_sq hη.le]
  have h24 : radialMoment ν 24 ≤ Cm * (η * (1 + elapsed)) ^ 8 :=
    ((CenteredRotatingDensity.radialMoment_eq_centered (hTop i) (hscl i) (b i t) (θ t) 24).2).trans_le (hm24 i)
  have hsqrt : Real.sqrt (radialMoment ν 24) ≤ Real.sqrt Cm * η ^ 4 * (1 + elapsed) ^ 4 := by
    calc
      _ ≤ Real.sqrt (Cm * (η * (1 + elapsed)) ^ 8) := Real.sqrt_le_sqrt h24
      _ = _ := by
        rw [Real.sqrt_mul hCm, show (η * (1 + elapsed)) ^ 8 = ((η * (1 + elapsed)) ^ 4) ^ 2 by ring,
          Real.sqrt_sq (by positivity : 0 ≤ (η * (1 + elapsed)) ^ 4), mul_pow]
        ring
  have hk : 0 ≤ k := by
    dsimp only [k, ActualAdaptedTimeCost.cost]
    have hW := (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t).coe_nonneg
    positivity
  refine ⟨hbound.1, ?_⟩
  exact rate_conversion hC0 hη he hH hk hy0 hρ hupper hlower hfirst hsqrt hbound.2.1 hbound.2.2

end EulerLean.Patch.SupportRadiusSourceRate
