import EulerLean.Patch.TransportedSupportRadiusRate
import EulerLean.Patch.PositiveAdaptedMaximum
import EulerLean.Patch.CenteredStreamMatching
import EulerLean.Patch.MatchingAdaptedTimeCostC1

/-!
# Actual transported source-radius rate from first-order matching fields

Source: the selected-jet prerequisite for (7.9), PDF pp.79--80.
The literal radius is the positive twenty-fourth root of the ORIGINAL
adapted scalar. Actual matching scalar C1 therefore proves its true C1
regularity away from the moving center. Genuine frame jets and the TRUE
literal correction derivative give its material chain; actual spatial
Hamiltonian tangency removes the frozen field before any estimate.

The unchanged self-tail, spatial adapted-radius and genuine averaged
remainder estimates give the selected bound. Probability interpolation
and actual rotating coordinates convert the physical moment bound to
literal rho powers. A final SAME original-interval RLF application
derives all current norms, masses, positivity, height and centroid jets;
a literal primitive supplies the angle. ONE conull time set precedes
ALL components and observation points. Material B retains independent
frozen and receiving indices, with no endpoint material-time premise.

The prescribed stream needs only smooth spatial slices and genuine
matching to the actual joint C1 velocity/Jacobian. No prescribed-stream
time jet, supplied scalar/radius regularity, material chain, radius ODE,
maximum derivative, future support bound or per-time retuning is input.
Variance and physical moment bounds remain honest independent inputs,
to be discharged by the source concentration/growth producers. This
module does not assert support-maximum Dini or closed label AC; those
require the separate compact-label/comparison argument.
-/

noncomputable section
namespace EulerLean.Patch.MatchingSourceSupportRateC1
open Set Filter MeasureTheory Euler TransportMoment AdaptedRadius AdaptedDerivativeBounds
  AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate MaterialStreamHessian
  RadialSelfMomentKernel HighMomentInterpolation
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem contDiffAt_radius_of_scalar (ε : ι → ℝ) (i : ι)
    {P : ℝ × Plane → ℝ} {p : Parameters ι × Plane}
    (hScalar : ContDiffAt ℝ 1 (scalar ε i P) p) (hoff : p.2 ≠ p.1.2.1 i) :
    ContDiffAt ℝ 1 (physicalRadius ε i P) p := by
  have hpos : 0 < scalar ε i P p := PositiveAdaptedMaximum.scalar_pos_off_center ε i P p.1 hoff
  have hroot : ContDiffAt ℝ 1 (fun z : ℝ => z ^ (1 / 24 : ℝ)) (scalar ε i P p) :=
    Real.contDiffAt_rpow_const_of_ne hpos.ne'
  have he : physicalRadius ε i P = fun q => (scalar ε i P q) ^ (1 / 24 : ℝ) :=
    funext fun q => PositiveAdaptedMaximum.physicalRadius_eq_root ε i P q.1 q.2
  rw [he]
  exact hroot.comp p hScalar

private theorem fderiv_parameterRadius_apply_of_differentiable (ε : ι → ℝ) (i : ι)
    {P : ℝ × Plane → ℝ} {a : Parameters ι} {y : Plane}
    (hR : DifferentiableAt ℝ (physicalRadius ε i P) (a, framePoint i a y)) (v : Plane) :
    fderiv ℝ (fun z => parameterRadius ε i P (a, z)) y v =
      fderiv ℝ (physicalRadius ε i P) (a, framePoint i a y)
        (0, rotation (Circle.exp a.2.2.1) v) := by
  have hf : HasFDerivAt (fun z => framePoint i a z)
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap y := by
    convert! (hasFDerivAt_const (a.2.1 i) y).add
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap.hasFDerivAt using 1
    simp only [zero_add]
  have hd := hR.hasFDerivAt.comp y ((hasFDerivAt_const a y).prodMk hf)
  have he : (fun z => parameterRadius ε i P (a, z)) =
      fun z => physicalRadius ε i P (a, framePoint i a z) :=
    funext fun z => (physicalRadius_framePoint ε i P a z).symm
  rw [he]
  change fderiv ℝ (physicalRadius ε i P ∘ fun z => (a, framePoint i a z)) y v = _
  rw [hd.fderiv]
  rfl

private theorem material_chain_of_actual_correction (ε : ι → ℝ) (i : ι)
    {P : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι}
    {t q : ℝ} {y : Plane} (ha : HasDerivAt a a' t)
    (hR : DifferentiableAt ℝ (physicalRadius ε i P) (a t, framePoint i (a t) y))
    (hCorrection : HasDerivAt (fun s => parameterCorrection ε i P (a s, y)) q t)
    (hθ : a'.2.2.1 = (a t).2.2.2) (v : Plane) :
    fderiv ℝ (physicalRadius ε i P) (a t, framePoint i (a t) y) (a', v) =
      parameterRadius ε i P (a t, y) * q +
      fderiv ℝ (fun z => parameterRadius ε i P (a t, z)) y
        ((rotation (Circle.exp (a t).2.2.1)).symm (v - a'.2.1 i) - (a t).2.2.2 • perp y) := by
  let w := a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)
  have hpath : HasDerivAt (fun s => (a s, framePoint i (a s) y)) (a', w) t :=
    ha.prodMk (hasDerivAt_framePoint i ha y)
  have ht0 := hR.hasFDerivAt.comp_hasDerivAt t hpath
  have ht : HasDerivAt (fun s => parameterRadius ε i P (a s, y))
      (fderiv ℝ (physicalRadius ε i P) (a t, framePoint i (a t) y) (a', w)) t := by
    convert! ht0 using 1
    exact funext fun s => (physicalRadius_framePoint ε i P (a s) y).symm
  have htime : HasDerivAt (fun s => parameterRadius ε i P (a s, y))
      (parameterRadius ε i P (a t, y) * q) t := by
    convert! hCorrection.exp.const_mul ‖y‖ using 1
    dsimp only [parameterRadius, radius, parameterCorrection]
    ring
  have heq := ht.unique htime
  rw [fderiv_parameterRadius_apply_of_differentiable ε i hR,
    map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply,
    ← AdaptedRadius.perp_rotation, ← hθ, ← heq, ← map_add]
  congr 1
  simp only [Prod.mk_add_mk, add_zero]
  congr 1
  dsimp only [w]
  abel

private theorem material_decomposition_of_actual_correction
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι)
    {P : ℝ × Plane → ℝ} {θ Ω : ℝ → ℝ} {t q : ℝ} {y : Plane}
    (hbJet : ∀ j, HasDerivAt (centroid (μ j)) (deriv (centroid (μ j)) t) t)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω (deriv Ω t) t)
    (hy : y ≠ 0) (hε : ε i ≠ 0) (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hb : ∀ j, j ≠ i → centroid (μ i) t ≠ centroid (μ j) t)
    (hx : ∀ j, j ≠ i → framePoint i (parameterPath (fun j => centroid (μ j)) θ Ω t) y ≠ centroid (μ j) t)
    (hPb : DifferentiableAt ℝ (fun x => P (t, x)) (centroid (μ i) t))
    (hPx : DifferentiableAt ℝ (fun x => P (t, x))
      (framePoint i (parameterPath (fun j => centroid (μ j)) θ Ω t) y))
    (hstreamb : perp (gradient (fun x => P (t, x)) (centroid (μ i) t)) =
      PointwiseClusterReplacement.exteriorVelocity ε μ u t (centroid (μ i) t))
    (hstreamx : perp (gradient (fun x => P (t, x))
      (framePoint i (parameterPath (fun j => centroid (μ j)) θ Ω t) y)) =
      PointwiseClusterReplacement.exteriorVelocity ε μ u t
        (framePoint i (parameterPath (fun j => centroid (μ j)) θ Ω t) y))
    (hScalar : ContDiffAt ℝ 1 (scalar ε i P)
      (parameterPath (fun j => centroid (μ j)) θ Ω t,
        framePoint i (parameterPath (fun j => centroid (μ j)) θ Ω t) y))
    (hCorrection : HasDerivAt (fun s => AdaptedTotalTimeBounds.totalCorrection ε
      (fun j => centroid (μ j)) θ Ω P i s y) q t)
    (hReg : DifferentiableAt ℝ (regularPointStream ε (fun j => centroid (μ j) t) i (fun x => P (t, x)))
      (framePoint i (parameterPath (fun j => centroid (μ j)) θ Ω t) y)) :
    let a := parameterPath (fun j => centroid (μ j)) θ Ω
    let F := fun z => parameterRadius ε i P (a t, z)
    ContDiffAt ℝ 1 (physicalRadius ε i P) (a t, framePoint i (a t) y) ∧
      fderiv ℝ (physicalRadius ε i P) (a t, framePoint i (a t) y)
          (deriv a t, u t (framePoint i (a t) y)) =
        fderiv ℝ F y (ε i • (canonicalVelocity (CenteredRotatingDensity.density
          (μ i t) (centroid (μ i) t) (θ t)) y - kernel y)) +
        F y * q + fderiv ℝ F y (IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t) y) := by
  let b := fun j => centroid (μ j)
  let a := parameterPath b θ Ω
  let F := fun z => parameterRadius ε i P (a t, z)
  have hoff : framePoint i (a t) y ≠ b i t := sub_ne_zero.mp (norm_pos_iff.mp (by
    simpa only [framePoint, a, parameterPath, CenteredRotatingDensity.norm_coordinates_sub] using norm_pos_iff.mpr hy))
  have hR := contDiffAt_radius_of_scalar ε i hScalar hoff
  have ha : HasDerivAt a (1, fun j => deriv (centroid (μ j)) t, Ω t, deriv Ω t) t :=
    hasDerivAt_parameterPath hbJet hθ hΩ
  have hC : HasDerivAt (fun s => parameterCorrection ε i P (a s, y)) q t := hCorrection
  have hchain := material_chain_of_actual_correction ε i ha
    (hR.differentiableAt (by norm_num)) hC rfl (u t (framePoint i (a t) y))
  have hsplit := AdaptedPhysicalRate.rotated_velocity_decomposition ε μ u i t (θ t) (Ω t)
    h1 hTop hb hx hPb hPx hstreamb hstreamx
  have htangent : fderiv ℝ F y
      (frozenField (regularPointStream ε (fun j => b j t) i (fun x => P (t, x)))
        (b i t) (θ t) (ε i) (Ω t) y) = 0 :=
    SupportRadiusMaterialRate.radius_tangent
      (P := regularPointStream ε (fun j => b j t) i (fun x => P (t, x)))
      (b := b i t) (θ := θ t) (ε := ε i) (Ω := Ω t) hy hε hReg
  refine ⟨hR, ?_⟩
  change fderiv ℝ (physicalRadius ε i P) (a t, framePoint i (a t) y)
    (deriv a t, u t (framePoint i (a t) y)) = _
  rw [ha.deriv]
  rw [hchain]
  change F y * q + fderiv ℝ F y
    ((rotation (Circle.exp (θ t))).symm
      (u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y) - deriv (centroid (μ i)) t) -
        Ω t • perp y) = _
  rw [hsplit, map_add, map_add, htangent, zero_add]
  ring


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


/-- Genuine selected physical-radius estimate using only first-order matching time data. -/
theorem selected_uniform_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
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
        (∀ j, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          (I j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ j, ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          (I j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ j s, s ∈ I j → ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u s)
          (Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
          LinearMap.trace ℝ Plane (spatialJacobian (Function.uncurry
            (ClusterVarianceDynamics.exteriorField ε μ u)) (s, x)).toLinearMap = 0) →
        (∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ψ (s, x))) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
          perp (gradient (fun z : Plane => Ψ (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x) →
        (∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A) →
        (∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) Ψ t i) (t, x)‖ ≤ B) →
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
    hs hsep hvar hbJet hθ hΩ I hI htI hV hG hSlice hdiv hΨ hstream hA hB hH i y hheight hηy hy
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
  have hΨb : DifferentiableAt ℝ (fun x => Ψ (t, x)) (b i t) :=
    (hΨ t).differentiable (by simp) _
  have hΨx : DifferentiableAt ℝ (fun z => Ψ (t, z)) (framePoint i (a t) y) :=
    (hΨ t).differentiable (by simp) _
  have hPsi2 (x : Plane) (_hx : ‖x - b i t‖ < 2 * r) : ContDiffAt ℝ 2 (fun z => Ψ (t, z)) x :=
    (hΨ t).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hVs : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t) (Metric.ball (b i t) (2 * r)) :=
    hSlice i t (htI i)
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
  have hScalarOn := CenteredStreamMatching.contDiffOn_actual_matching_scalar ε i (hI i)
    (by positivity : 0 < 2 * r) (hV i) (hSlice i) (hdiv i)
    (fun s _ => (hΨ s).differentiable (by simp) |>.differentiableOn)
    (fun p hp => hstream i p.1 hp.1 p.2 hp.2)
  have hDomain : (a t, framePoint i (a t) y) ∈
      domain i (I i ×ˢ Metric.ball (b i t) (2 * r)) :=
    ⟨⟨htI i, hxBall⟩, ⟨htI i, hbBall⟩, hclear.2.2⟩
  have hScalar := hScalarOn.contDiffAt
    ((isOpen_domain i ((hI i).prod Metric.isOpen_ball)).mem_nhds hDomain)
  have htime := MatchingAdaptedTimeCostC1.time_bound_at ε μ u Ψ c vframe θ Ω t hε h1 hTop hpos hmass hu hspeed
    hr hell hrl hCvar hAsel hB0 hH0 hs hsep hvar hbJet hθ hΩ I hI htI hV hG hSlice hdiv
    (fun j s _ => (hΨ s).differentiable (by simp) |>.differentiableOn) hstream hA hB hH i hyr
  have hReg := (UniformAdaptedBounds.regularPointStream_hessian_bound
    (centers := fun j => b j t) (Ψ := fun x => Ψ (t, x)) (x := framePoint i (a t) y)
    hell hr hrl hε i (hsep i)
    (hxp.trans (by linarith : r < 2 * r)) (hPsi2 _ (hxp.trans (by linarith : r < 2 * r)))
    (hPsiH _ (hxp.trans (by linarith : r < 2 * r)))).1.differentiableAt (by norm_num)
  have hdecomp := material_decomposition_of_actual_correction ε μ u i
    hbActual hθ hΩ hy0 heps (h1 i) (hTop i) hbb hxb hΨb hΨx hsb hsx hScalar htime.1 hReg
  have hV2 (j : ι) (x : Plane) (hx : ‖x - b j t‖ < 2 * r) :
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x := by
    have hsl : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (b j t) (2 * r)) :=
      hSlice j t (htI j)
    exact (hsl.contDiffAt (Metric.isOpen_ball.mem_nhds
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hrem := SupportRadiusEstimate.rotated_remainder_bound_at ε μ u Ψ t hε h1 hTop hpos hmass hu hspeed hr hell hrl
    hs hsep (fun j => hstream j t (htI j) _ (Metric.mem_ball_self (by positivity))) hV2 hH i (hbJet i) (θ t) hyr
  have hEb : E ≤ C * η ^ 2 * (1 + H) :=
    variance_remainder_absorption (fun j => CorrectedEnergyStatic.variance (μ j t)) i
      (fun j => integral_nonneg_of_ae ((hpos j).mono fun z hz => mul_nonneg hz (sq_nonneg _)))
      hJ0 hH0 hCvar hvar hCJC hrem
  have hq : |deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t| ≤ Q * k * ‖y‖ ^ 2 := by
    have heq : deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t =
        MatchingAdaptedTimeCostC1.timeRate ε μ u Ψ c vframe θ Ω i t y := htime.1.deriv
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
  refine ⟨hdecomp.1, hEb, ?_⟩
  change |fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) (deriv a t, u t (framePoint i (a t) y))| ≤ _
  rw [hdecomp.2]
  rw [← htime.1.deriv]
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


/-- Literal source (7.9), with actual rho, unchanged phase and genuine first-order matching data. -/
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
        (∀ j, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          (I j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ j, ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
          (I j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ j s, s ∈ I j → ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u s)
          (Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
          LinearMap.trace ℝ Plane (spatialJacobian (Function.uncurry
            (ClusterVarianceDynamics.exteriorField ε μ u)) (s, x)).toLinearMap = 0) →
        (∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ψ (s, x))) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
          perp (gradient (fun z : Plane => Ψ (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x) →
        (∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A) →
        (∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) Ψ t i) (t, x)‖ ≤ B) →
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
    selected_uniform_bound (ι := ι) hell hr hrl hA0 hΩ0 hCvar
  obtain ⟨Rc, hRc, _, _, Cq, hCq, D, hD, hComp⟩ :=
    UniformAdaptedBounds.source_uniform_spatial_bounds (ι := ι) (k := 12) hell hr hrl hA0 hΩ0 (by norm_num)
  let R := min Re Rc
  let C := C0 * (1 + Real.sqrt Cvar * (Real.exp 1) ^ 2 + Real.sqrt Cm * (Real.exp 1) ^ 12 + C0 + (Real.exp 1) ^ 3)
  refine ⟨R, lt_min hRe hRc, (min_le_left _ _).trans hRer, (min_le_left _ _).trans hReell,
    C, by dsimp only [C]; positivity, ?_⟩
  intro ε μ u Ψ c vframe θ Ω t hε h1 hTop hpos hmass hu U hspeed η elapsed A B H hη he hAsel hAle hB hH hΩbound
    hs hsep hvar hm24 hbJet hθ hΩ I hI htI hV hG hSlice hdiv hΨ hstream hA hMat hHess i y hheight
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
    (hΨ t).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hVs : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
      (Metric.ball (b i t) (2 * r)) :=
    hSlice i t (htI i)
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
    hs hsep hvar hbJet hθ hΩ I hI htI hV hG hSlice hdiv hΨ hstream hA hMat hHess i y hheight hηy hyRe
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


/-- SAME original physical transport derives all current density certificates and one
conull time set BEFORE every component and observation point in (7.9). -/
theorem transported_source_uniform_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 Cvar Cm : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) (hCvar : 0 ≤ Cvar) (hCm : 0 ≤ Cm) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C > 0,
      ∀ {η T spre : ℝ}, 0 < η → 0 < T → 0 ≤ spre →
      ∀ (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
        (u X Y : ℝ → Plane → Plane),
        Flow.IsInvertibleRegularLagrangianFlowOn T u X Y →
        (∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X) →
        (∀ j, |ε j| = 1) →
        (∀ j, MemLp (μ₀ j) 1 volume) → (∀ j, MemLp (μ₀ j) ⊤ volume) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), μ₀ j x ≤ (Real.pi * η ^ 2)⁻¹) →
        (∀ j, (∫ x : Plane, μ₀ j x) = 1) → (∀ j, HasCompactSupport (μ₀ j)) →
        (∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) →
        AEStronglyMeasurable (Function.uncurry u)
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) →
        ∀ U : ℝ, 0 ≤ U → (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) →
        ∀ (Ψ : ℝ × Plane → ℝ) (c vframe : ℝ → Plane) (Ω A B H : ℝ → ℝ),
        AbsolutelyContinuousOnInterval Ω 0 T →
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) → (∀ t ∈ Icc (0 : ℝ) T, A t ≤ A0) →
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t) → (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t) →
        (∀ t ∈ Icc (0 : ℝ) T, |Ω t| ≤ Ω0) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖) →
        (∀ t ∈ Icc (0 : ℝ) T, (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j,
          (∫ x : Plane, μ j t x * ‖x - centroid (μ j) t‖ ^ 24) ≤ Cm * (η * (1 + (spre + t))) ^ 8) →
        ∀ J : ℝ → ι → Set ℝ,
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j, IsOpen (J t j)) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j, t ∈ J t j) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j,
          ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (J t j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j,
          ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
            (J t j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j s, s ∈ J t j →
          ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u s)
            (Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j s, s ∈ J t j →
          ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
            LinearMap.trace ℝ Plane (spatialJacobian (Function.uncurry
              (ClusterVarianceDynamics.exteriorField ε μ u)) (s, x)).toLinearMap = 0) →
        (∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ψ (s, x))) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j s, s ∈ J t j →
          ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
            perp (gradient (fun z : Plane => Ψ (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A t) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) Ψ t i) (t, x)‖ ≤ B t) →
        (∀ t ∈ Ioo (0 : ℝ) T, ∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H t) →
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ (i : ι) (y : Plane),
          let a := parameterPath (fun j => centroid (μ j)) (TransportedSupportRadiusRate.angle Ω) Ω
          let ρ := physicalRadius ε i Ψ (a t, framePoint i (a t) y)
          Real.exp 1 * η ≤ ρ → ‖y‖ < R →
          let k := ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
            (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t) (Ω t) (deriv Ω t)
          ContDiffAt ℝ 1 (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) ∧
            |fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y)
              (deriv a t, u t (framePoint i (a t) y))| ≤
              C * (η / ρ ^ 2 + η ^ 3 * (1 + (spre + t)) ^ 4 / ρ ^ 12 + η ^ 2 * (1 + H t) + k * ρ ^ 3) := by
  obtain ⟨R, hR, hRr, hRell, C, hC, hRate⟩ :=
    source_uniform_bound (ι := ι) hell hr hrl hA0 hΩ0 hCvar hCm
  refine ⟨R, hR, hRr, hRell, C, hC, ?_⟩
  intro η T spre hη hT hpre ε μ μ₀ u X Y hflow htransport hε h1 hTop hpos hheight hmass hc hμ hu U hU hspeed
    Ψ c vframe Ω A B H hΩ hAsel hAle hB0 hH0 hΩbound hs hsep hvar hm24 J hJ htJ hV hG hSlice hdiv hΨ hstream hA hB hH
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport j)
      (h1 j) (hTop j) (hpos j) (hmass j) ht
  have hCurrentHeight (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), μ j t x ≤ (Real.pi * η ^ 2)⁻¹ := by
    have hi := hflow.inverse_at t ht
    have heq := (hi.transport_iff (μ j t) (μ₀ j)).mp (htransport j t ht)
    filter_upwards [heq, hi.inverse_measurePreserving.quasiMeasurePreserving.ae (hheight j)] with x hx hh
    rw [hx]
    exact hh
  have hcent (j : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport j)
    (memLp_one_iff_integrable.mp (h1 j)) (hc j) (hμ j) hu hU hspeed
  have hΩHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hΩint : IntervalIntegrable Ω volume 0 T := hΩ.continuousOn.intervalIntegrable
  have hθHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt (TransportedSupportRadiusRate.angle Ω) (Ω t) t :=
    IntegratedGronwall.ae_hasDerivAt_primitive hT.le hΩint
  filter_upwards [ae_all_iff.mpr (fun j => (hcent j).2.2.1), hΩHD, hθHD,
    hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t hbt hΩt hθt hut htm
  have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
  intro i y
  dsimp only
  intro hcontact hy
  exact hRate ε μ u Ψ c vframe (TransportedSupportRadiusRate.angle Ω) Ω t hε
    (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.1)
    (fun j => (hp t ht j).2.2.2) hut U (hspeed t ht) η (spre + t) (A t) (B t) (H t)
    hη (add_nonneg hpre ht.1) (hAsel t ht) (hAle t ht) (hB0 t ht) (hH0 t ht) (hΩbound t ht)
    (hs t ht) (hsep t ht) (hvar t ht) (hm24 t ht) hbt hθt hΩt
    (J t) (hJ t htm) (htJ t htm) (hV t htm) (hG t htm) (hSlice t htm)
    (hdiv t htm) hΨ (hstream t htm) (hA t htm) (hB t htm) (hH t htm)
    i y (hCurrentHeight t ht i) hcontact hy

end EulerLean.Patch.MatchingSourceSupportRateC1
