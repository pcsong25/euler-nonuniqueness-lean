import EulerLean.Patch.SupportRadiusMaterialRate
import EulerLean.Patch.SupportVelocityTail
import EulerLean.Patch.UniformAdaptedBounds
import EulerLean.Patch.ActualAdaptedTimeCost

/-!
# Actual selected-jet material radius estimate

Source: the pointwise material-radius estimate underlying (7.9), PDF
pp.79--80. ONE radius and constant are fixed before all source parameters.
The spatial derivative and comparability come from the actual stream;
the literal temporal derivative is bounded through actual centroid
dynamics and source cost. The regular error below is the NORM OF THE
ACTUAL rotated physical remainder; its quadratic-variance and eta-squared
bounds are proved here, rather than assigned as error-field hypotheses.
The fixed A0 bounds the uniform spatial calculus; the actual selected
0<=A<=A0 is retained in the temporal cost, including the |Omega|*A term.
No support maximum, radius ODE, or moment-growth conclusion is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SupportRadiusEstimate

open Set Filter MeasureTheory Euler TransportMoment AdaptedRadius AdaptedDerivativeBounds
  AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate MaterialStreamHessian
  RadialSelfMomentKernel
open scoped ENNReal Topology

/-- The literal rotated remainder at a genuine centroid-average jet has
the actual quadratic-variance bound. No remainder estimate is an input. -/
theorem rotated_remainder_bound_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (Ψ : ℝ × Plane → ℝ)
    (t : ℝ) (hε : ∀ j, |ε j| = 1)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x)
    (hmass : ∀ j, (∫ x : Plane, μ j t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r ell H : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0)
    (hsep : ∀ i j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖)
    (hstream : ∀ j, perp (gradient (fun x : Plane => Ψ (t, x)) (centroid (μ j) t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centroid (μ j) t))
    (hV : ∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x)
    (hH : ∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t)) x‖ ≤ H)
    (i : ι) (hb : HasDerivAt (centroid (μ i)) (centroidRate (μ i) u t) t)
    (θ : ℝ) {y : Plane} (hy : ‖y‖ < r) :
    ‖IntervalClusterRemainder.rotatedRemainder ε μ u i t θ y‖ ≤
      ((128 + 256 * (Fintype.card ι : ℝ)) / ell ^ 3) *
        (∑ j, CorrectedEnergyStatic.variance (μ j t)) +
          H * CorrectedEnergyStatic.variance (μ i t) := by
  let V := PointwiseClusterReplacement.exteriorVelocity ε μ u
  let x := CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y
  have hfield (z : Plane) : u t z =
      canonicalVelocity (ClusterEnergy.vorticity ε (fun j => μ j t)) z + V t z := by
    dsimp only [V, PointwiseClusterReplacement.exteriorVelocity]
    abel
  have hsrc := CentroidDynamics.sourceRate_eq_centroidRate ε μ u V h1 hTop hmass hu hspeed hfield i
  have hpoint := ClusterSourceEnergyRate.pointVelocity_eq ε μ u Ψ t hstream i
  change PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) Ψ t i =
    CentroidDynamics.pointVelocity ε μ V i t at hpoint
  have hdefect : ActualAdaptedTimeCost.centroidDefect ε μ u Ψ t i =
      CentroidDynamics.internalError ε μ i t + CentroidDynamics.exteriorError (μ i) V t := by
    unfold ActualAdaptedTimeCost.centroidDefect
    rw [← hsrc.2.2.2, CentroidDynamics.sourceRate, hpoint]
    abel
  have heq : PointwiseClusterReplacement.centeredRemainder ε μ u i t x =
      PointwiseClusterReplacement.replacementError ε (fun j => μ j t) i x -
        ActualAdaptedTimeCost.centroidDefect ε μ u Ψ t i := by
    have hh := PointwiseClusterReplacement.source_remainder_eq ε μ u i t h1 hTop x
    rw [hsrc.2.2.2, ← hb.deriv] at hh
    change PointwiseClusterReplacement.centeredRemainder ε μ u i t x = _ at hh
    rw [hdefect]
    exact hh.trans (by abel)
  have hrep := PointwiseClusterReplacement.replacement_bound ε (fun j => μ j t) i hε h1 hTop hpos
    hmass hr hell hrl hs (hsep i) (show ‖x - centroid (μ i) t‖ < r by
      simpa only [x, CenteredRotatingDensity.norm_coordinates_sub] using hy)
  have hdelta := ActualAdaptedTimeCost.centroidDefect_bound_at ε μ u Ψ t hε h1 hTop hpos hmass
    hu hspeed hr hell (by linarith) hs hsep hstream hV hH i
  rw [IntervalClusterRemainder.norm_rotatedRemainder]
  change ‖PointwiseClusterReplacement.centeredRemainder ε μ u i t x‖ ≤ _
  rw [heq]
  apply (norm_sub_le _ _).trans
  have hrep' : ‖PointwiseClusterReplacement.replacementError ε (fun j => μ j t) i x‖ ≤
      (128 / ell ^ 3) * ∑ j, CorrectedEnergyStatic.variance (μ j t) := hrep.2
  exact (add_le_add hrep' hdelta).trans_eq (by ring)

private theorem variance_remainder_absorption {ι : Type*} [Fintype ι]
    (I : ι → ℝ) (i : ι) {E J H Cvar C η : ℝ}
    (hI : ∀ j, 0 ≤ I j) (hJ : 0 ≤ J) (hH : 0 ≤ H) (hCvar : 0 ≤ Cvar)
    (hvar : (∑ j, I j) ≤ Cvar * η ^ 2) (hC : (J + 1) * Cvar ≤ C)
    (hE : E ≤ J * (∑ j, I j) + H * I i) : E ≤ C * η ^ 2 * (1 + H) := by
  have hIi : I i ≤ Cvar * η ^ 2 :=
    (Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ i)).trans hvar
  calc
    E ≤ (J + H) * Cvar * η ^ 2 := hE.trans
      ((add_le_add (mul_le_mul_of_nonneg_left hvar hJ)
        (mul_le_mul_of_nonneg_left hIi hH)).trans_eq (by ring))
    _ ≤ (J + 1) * Cvar * η ^ 2 * (1 + H) := by
      have hpoly : J + H ≤ (J + 1) * (1 + H) := by nlinarith only [mul_nonneg hJ hH]
      calc
        (J + H) * Cvar * η ^ 2 = (J + H) * (Cvar * η ^ 2) := by ring
        _ ≤ ((J + 1) * (1 + H)) * (Cvar * η ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (mul_nonneg hCvar (sq_nonneg η))
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (sq_nonneg η)) (by positivity)

/-- Uniform estimate for the actual physical scalar derivative at a
genuine source jet. The selected centroid jets are actual velocity
averages, and the temporal coefficient is DERIVED from their source data. -/
theorem source_uniform_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 Cvar : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) (hCvar : 0 ≤ Cvar) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C > 0,
      ∀ (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (Ψ : ℝ × Plane → ℝ)
        (c vframe : ℝ → Plane) (θ Ω : ℝ → ℝ) (t : ℝ),
        (∀ j, |ε j| = 1) →
        (∀ j, MemLp (μ j t) 1 volume) → (∀ j, MemLp (μ j t) ⊤ volume) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x) → (∀ j, (∫ x : Plane, μ j t x) = 1) →
        AEStronglyMeasurable (u t) volume →
        ∀ U : ℝ, (∀ x : Plane, ‖u t x‖ ≤ U) →
        ∀ η A B H : ℝ, 0 < η → 0 ≤ A → A ≤ A0 → 0 ≤ B → 0 ≤ H → |Ω t| ≤ Ω0 →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0) →
        (∀ i j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖) →
        (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2 →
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
        (∀ᵐ x ∂(volume : Measure Plane), μ i t x ≤ (Real.pi * η ^ 2)⁻¹) → η ≤ ‖y‖ → ‖y‖ < R →
        let a := parameterPath (fun j => centroid (μ j)) θ Ω
        let ν := CenteredRotatingDensity.density (μ i t) (centroid (μ i) t) (θ t)
        let E := ‖IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t) y‖
        let k := ActualAdaptedTimeCost.cost η A B H
          (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t) (Ω t) (deriv Ω t)
        ContDiffAt ℝ 1 (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) ∧
          E ≤ C * η ^ 2 * (1 + H) ∧
          |fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y)
            (deriv a t, u t (framePoint i (a t) y))| ≤
            C * (radialMoment ν 1 / ‖y‖ ^ 2 + η⁻¹ * Real.sqrt (radialMoment ν 24) / ‖y‖ ^ 12 + E + k * ‖y‖ ^ 3) := by
  obtain ⟨R, hR, hRr, hRell, Cq, hCq, D, hD, hU⟩ :=
    UniformAdaptedBounds.source_uniform_spatial_bounds (ι := ι) (k := 12) hell hr hrl hA0 hΩ0 (by norm_num)
  let T := (2 : ℝ) ^ 12 * (2 * Real.pi + 2)
  let Q := ActualAdaptedTimeCost.boundConstant (Fintype.card ι) ell Cvar
  let J := (128 + 256 * (Fintype.card ι : ℝ)) / ell ^ 3
  let C := 1 + 2 * D + D * T + D + Real.exp 1 * Q + (J + 1) * Cvar
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hQ0 : 0 ≤ Q := ActualAdaptedTimeCost.boundConstant_nonneg (Nat.cast_nonneg _) hell hCvar
  have hJ0 : 0 ≤ J := by dsimp only [J]; positivity
  have hDT0 := mul_nonneg hD0 hT0
  have hEQ0 := mul_nonneg (Real.exp_nonneg 1) hQ0
  have hJC0 := mul_nonneg (show 0 ≤ J + 1 by positivity) hCvar
  have hC2D : 2 * D ≤ C := by dsimp only [C]; linarith only [hD0, hDT0, hEQ0, hJC0]
  have hCDT : D * T ≤ C := by dsimp only [C]; linarith only [hD0, hDT0, hEQ0, hJC0]
  have hCD : D ≤ C := by dsimp only [C]; linarith only [hD0, hDT0, hEQ0, hJC0]
  have hCEQ : Real.exp 1 * Q ≤ C := by dsimp only [C]; linarith only [hD0, hDT0, hEQ0, hJC0]
  have hCJC : (J + 1) * Cvar ≤ C := by dsimp only [C]; linarith only [hD0, hDT0, hEQ0, hJC0]
  refine ⟨R, hR, hRr, hRell, C, by dsimp only [C]; positivity, ?_⟩
  intro ε μ u Ψ c vframe θ Ω t hε h1 hTop hpos hmass hu U hspeed η A B H hη hAsel hAle hB0 hH0 hΩbound
    hs hsep hvar hbJet hθ hΩ I hI htI hV hΨ hstream hA hB hH i y hheight hηy hy
  let b := fun j => centroid (μ j)
  let a := parameterPath b θ Ω
  let S := regularPointStream ε (fun j => b j t) i (fun x => Ψ (t, x))
  let F := radius S (b i t) (θ t) (ε i) (Ω t)
  let ν := CenteredRotatingDensity.density (μ i t) (b i t) (θ t)
  let E := ‖IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t) y‖
  let k := ActualAdaptedTimeCost.cost η A B H
    (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t) (Ω t) (deriv Ω t)
  have hyr : ‖y‖ < r := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hη.trans_le hηy)
  have hxp : ‖framePoint i (a t) y - b i t‖ < r := by
    simpa only [framePoint, a, parameterPath, CenteredRotatingDensity.norm_coordinates_sub] using hyr
  have hclear := mem_domain_of_separation (U := Set.univ) (p := (a t, framePoint i (a t) y)) i
    hell hrl (hsep i) hxp (mem_univ _) (mem_univ _)
  have hxb (j : ι) (hj : j ≠ i) : framePoint i (a t) y ≠ b j t :=
    (hclear.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1
  have hbb (j : ι) (hj : j ≠ i) : b i t ≠ b j t :=
    (hclear.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).2
  have hbBall : b i t ∈ Metric.ball (b i t) (2 * r) := Metric.mem_ball_self (by positivity)
  have hxBall : framePoint i (a t) y ∈ Metric.ball (b i t) (2 * r) := by
    exact Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hxp.trans (by linarith : r < 2 * r))
  have hΨb := hΨ i t (htI i) (b i t) hbBall
  have hΨx := hΨ i t (htI i) (framePoint i (a t) y) hxBall
  have hPsi2 (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (fun z => Ψ (t, z)) x :=
    ((hΨ i t (htI i) x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hVs : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t) (Metric.ball (b i t) (2 * r)) :=
    (hV i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htI i, hx⟩)
  have hPsiH (x : Plane) (hx : ‖x - b i t‖ < 2 * r) : ‖secondDerivative (fun z => Ψ (t, z)) x‖ ≤ A0 := by
    have hxin : x ∈ Metric.ball (b i t) (2 * r) := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball (hstream i t (htI i)) hxin
      ((hVs.contDiffAt (Metric.isOpen_ball.mem_nhds hxin)).differentiableAt (by simp))]
    exact (hA i x hx).trans hAle
  have hspatial := hU ε (fun j => b j t) i (fun x => Ψ (t, x)) (θ t) (Ω t)
    hε (hsep i) hPsi2 hPsiH hΩbound y hy
  have hgrad : ‖fderiv ℝ F y‖ ≤ D := by
    rw [← norm_gradient_eq_fderiv]
    exact (hspatial.2.2.2.2.2.2.2 hy0).2
  have hrad : F y ≤ Real.exp 1 * ‖y‖ := hspatial.2.2.2.2.1
  have hrad0 : 0 ≤ F y := (radius_pos (P := S) (b := b i t) (θ := θ t) (ε := ε i) (Ω := Ω t) hy0).le
  have hext : ClusterVarianceDynamics.exteriorField ε μ u = PointwiseClusterReplacement.exteriorVelocity ε μ u := rfl
  have hsb := hstream i t (htI i) (b i t) hbBall
  have hsx := hstream i t (htI i) (framePoint i (a t) y) hxBall
  rw [hext] at hsb hsx
  have hbActual (j : ι) : HasDerivAt (centroid (μ j)) (deriv (centroid (μ j)) t) t :=
    (hbJet j).differentiableAt.hasDerivAt
  have heps : ε i ≠ 0 := by intro he; have hh := hε i; norm_num [he] at hh
  have hdecomp := SupportRadiusMaterialRate.material_rate_decomposition ε μ u i
    hbActual hθ hΩ hy0 heps (h1 i) (hTop i) hbb hxb hΨb hΨx hsb hsx
  have htime := ActualAdaptedTimeCost.time_bound_at ε μ u Ψ c vframe θ Ω t hε h1 hTop hpos hmass hu hspeed
    hr hell hrl hCvar hAsel hB0 hH0 hs hsep hvar hbJet hθ hΩ I hI htI hV hΨ hstream hA hB hH i hyr
  have hV2 (j : ι) (x : Plane) (hx : ‖x - b j t‖ < 2 * r) :
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x := by
    have hsl : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (b j t) (2 * r)) :=
      (hV j).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨htI j, hz⟩)
    exact (hsl.contDiffAt (Metric.isOpen_ball.mem_nhds
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hrem := rotated_remainder_bound_at ε μ u Ψ t hε h1 hTop hpos hmass hu hspeed hr hell hrl
    hs hsep (fun j => hstream j t (htI j) _ (Metric.mem_ball_self (by positivity))) hV2 hH i (hbJet i) (θ t) hyr
  have hEb : E ≤ C * η ^ 2 * (1 + H) :=
    variance_remainder_absorption (fun j => CorrectedEnergyStatic.variance (μ j t)) i
      (fun j => integral_nonneg_of_ae ((hpos j).mono fun z hz => mul_nonneg hz (sq_nonneg _)))
      hJ0 hH0 hCvar hvar hCJC hrem
  have hq : |deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t| ≤ Q * k * ‖y‖ ^ 2 := by
    have heq : deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t =
        ActualAdaptedTimeCost.timeRate ε μ u Ψ c vframe θ Ω i t y := htime.1.deriv
    rw [heq]
    exact htime.2
  have hk : 0 ≤ k := by
    dsimp only [k, ActualAdaptedTimeCost.cost]
    have hW := (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t).coe_nonneg
    positivity
  have hν1 := (CenteredRotatingDensity.memLp_density_iff (μ i t) (b i t) (θ t) 1).mpr (h1 i)
  have hνTop := (CenteredRotatingDensity.memLp_density_iff (μ i t) (b i t) (θ t) ⊤).mpr (hTop i)
  have hνpos := (CenteredRotatingDensity.coordinates_measurePreserving (b i t) (θ t)).quasiMeasurePreserving.ae (hpos i)
  have hνheight := (CenteredRotatingDensity.coordinates_measurePreserving (b i t) (θ t)).quasiMeasurePreserving.ae hheight
  have hνmass := (CenteredRotatingDensity.mass_one (h1 i) (hmass i) (b i t) (θ t)).2
  have hscl : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i t) r → μ i t x = 0 := by
    filter_upwards [hs i] with x hx
    exact fun hn => hx (fun hh => hn (Metric.ball_subset_closedBall hh))
  have hνs := CenteredRotatingDensity.ae_support_closedBall hscl (θ t)
  have hself := (SupportVelocityTail.canonical_sub_point_bound hν1 hνTop hνpos hνmass hνs hη hνheight hηy).2
  let X := radialMoment ν 1 / ‖y‖ ^ 2
  let Y := η⁻¹ * Real.sqrt (radialMoment ν 24) / ‖y‖ ^ 12
  have hX : 0 ≤ X := div_nonneg (integral_nonneg_of_ae (hνpos.mono fun z hz => mul_nonneg hz (by positivity))) (sq_nonneg _)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hself' : ‖canonicalVelocity ν y - kernel y‖ ≤ 2 * X + T * Y := hself.trans_eq (by dsimp only [X, Y, T]; ring)
  have hS : |fderiv ℝ F y (ε i • (canonicalVelocity ν y - kernel y))| ≤ D * (2 * X + T * Y) := by
    apply (show |fderiv ℝ F y _| ≤ ‖fderiv ℝ F y‖ * ‖ε i • (canonicalVelocity ν y - kernel y)‖ from by
      simpa only [Real.norm_eq_abs] using (fderiv ℝ F y).le_opNorm _).trans
    rw [norm_smul, Real.norm_eq_abs, hε i, one_mul]
    exact mul_le_mul hgrad hself' (norm_nonneg _) hD0
  have hT : |F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t| ≤
      Real.exp 1 * Q * (k * ‖y‖ ^ 3) := by
    rw [abs_mul, abs_of_nonneg hrad0]
    exact (mul_le_mul hrad hq (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hE : |fderiv ℝ F y (IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t) y)| ≤ D * E := by
    apply (show |fderiv ℝ F y _| ≤ ‖fderiv ℝ F y‖ * E from by
      simpa only [Real.norm_eq_abs] using (fderiv ℝ F y).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)
  have hoff : framePoint i (a t) y ≠ b i t := sub_ne_zero.mp (norm_pos_iff.mp (by
    simpa only [framePoint, a, parameterPath, CenteredRotatingDensity.norm_coordinates_sub] using norm_pos_iff.mpr hy0))
  refine ⟨contDiffAt_physicalRadius ε i hoff hxb hbb hΨx hΨb, hEb, ?_⟩
  change |fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) (deriv a t, u t (framePoint i (a t) y))| ≤ _
  rw [hdecomp]
  calc
    _ ≤ (|fderiv ℝ F y (ε i • (canonicalVelocity ν y - kernel y))| +
        |F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t|) +
        |fderiv ℝ F y (IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t) y)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ D * (2 * X + T * Y) + Real.exp 1 * Q * (k * ‖y‖ ^ 3) + D * E := add_le_add (add_le_add hS hT) hE
    _ ≤ _ := by
      have hE0 : 0 ≤ E := norm_nonneg _
      have hK : 0 ≤ k * ‖y‖ ^ 3 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hC2D hX, mul_le_mul_of_nonneg_right hCDT hY,
        mul_le_mul_of_nonneg_right hCD hE0, mul_le_mul_of_nonneg_right hCEQ hK]

end EulerLean.Patch.SupportRadiusEstimate
