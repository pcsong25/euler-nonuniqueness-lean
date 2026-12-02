import EulerLean.Patch.AdaptedPhysicalRate

/-!
# Genuine integral decomposition of the adapted material rate

Source: the three terms before (7.7), PDF pp.78--79. The actual
pointwise moving-frame identity is integrated only after the three
literal summands have genuine L1 certificates. These certificates are
supplied by the separate self, temporal and regular-remainder estimates;
this assembly lemma does not assume a moment equation or growth bound.
The physical density's integrability follows by the actual inverse MP
coordinates. No common all-time spatial AE set is asserted.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedRateIntegral

open Set Filter MeasureTheory Euler TransportMoment AdaptedRadius AdaptedParameterScalar
  AdaptedRateDecomposition PointwiseClusterReplacement IntervalClusterRemainder
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact self + time + regular-remainder decomposition of the natural
physical material rate. The explicit L1 inputs concern the actual three
integrands and are discharged by the independent quantitative leaves. -/
theorem rate_eq_three_integrals (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (i : ι) {Ψ : ℝ × Plane → ℝ} {θ Ω : ℝ → ℝ}
    {t R r : ℝ} (hr : 0 < r) (hRr : R < r)
    (hbJet : ∀ j, HasDerivAt (centroid (μ j)) (deriv (centroid (μ j)) t) t)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω (deriv Ω t) t)
    (hε : ε i ≠ 0) (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (hb : ∀ j, j ≠ i → centroid (μ i) t ≠ centroid (μ j) t)
    (hx : ∀ y : Plane, ‖y‖ < r → ∀ j, j ≠ i →
      CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y ≠ centroid (μ j) t)
    (hΨ : ∀ x : Plane, ‖x - centroid (μ i) t‖ < r → ContDiffAt ℝ 3 Ψ (t, x))
    (hstream : ∀ x : Plane, ‖x - centroid (μ i) t‖ < r →
      perp (gradient (fun z => Ψ (t, z)) x) = exteriorVelocity ε μ u t x) :
    let b := fun j => centroid (μ j)
    let a := parameterPath b θ Ω
    let ρ := CenteredRotatingDensity.density (μ i t) (b i t) (θ t)
    let F := fun z => parameterPower ε i Ψ (a t, z)
    Integrable (fun y : Plane => ρ y * fderiv ℝ F y (canonicalVelocity ρ y - kernel y)) volume →
    Integrable (fun y : Plane => ρ y *
      (24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t)) volume →
    Integrable (fun y : Plane => ρ y * fderiv ℝ F y (rotatedRemainder ε μ u i t (θ t) y)) volume →
    Integrable (fun x : Plane => μ i t x *
      fderiv ℝ (scalar ε i Ψ) (a t, x) (deriv a t, u t x)) volume ∧
    ParameterScalarTransport.rate (scalar ε i Ψ) a (μ i) u t =
      ε i * (∫ y : Plane, ρ y * fderiv ℝ F y (canonicalVelocity ρ y - kernel y)) +
      (∫ y : Plane, ρ y *
        (24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t)) +
      ∫ y : Plane, ρ y * fderiv ℝ F y (rotatedRemainder ε μ u i t (θ t) y) := by
  let b := fun j => centroid (μ j)
  let a := parameterPath b θ Ω
  let ρ := CenteredRotatingDensity.density (μ i t) (b i t) (θ t)
  let F := fun z => parameterPower ε i Ψ (a t, z)
  dsimp only
  intro hself htime hrem
  let M := fun y : Plane => ρ y * fderiv ℝ (scalar ε i Ψ)
    (a t, CenteredRotatingDensity.coordinates (b i t) (θ t) y)
    (deriv a t, u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y))
  let H := fun x : Plane => μ i t x * fderiv ℝ (scalar ε i Ψ) (a t, x) (deriv a t, u t x)
  let S := fun y : Plane => ε i * (ρ y * fderiv ℝ F y (canonicalVelocity ρ y - kernel y))
  let Q := fun y : Plane => ρ y *
    (24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t)
  let W := fun y : Plane => ρ y * fderiv ℝ F y (rotatedRemainder ε μ u i t (θ t) y)
  have hS : Integrable S volume := hself.const_mul (ε i)
  have hQ : Integrable Q volume := htime
  have hW : Integrable W volume := hrem
  have hρs := CenteredRotatingDensity.ae_support_closedBall hs (θ t)
  have heq : M =ᵐ[volume] fun y => S y + Q y + W y := by
    filter_upwards [hρs] with y hys
    by_cases hin : y ∈ Metric.closedBall (0 : Plane) R
    · have hyr : ‖y‖ < r :=
        (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hin).trans_lt hRr
      have hyphys : ‖CenteredRotatingDensity.coordinates (b i t) (θ t) y - b i t‖ < r := by
        simpa only [CenteredRotatingDensity.norm_coordinates_sub] using hyr
      have hbphys : ‖b i t - b i t‖ < r := by simpa only [sub_self, norm_zero] using hr
      have hd := AdaptedPhysicalRate.material_rate_decomposition ε μ u i hbJet hθ hΩ hε h1 hTop
        hb (hx y hyr) (hΨ (b i t) hbphys)
        (hΨ (CenteredRotatingDensity.coordinates (b i t) (θ t) y) hyphys)
        (hstream (b i t) hbphys)
        (hstream (CenteredRotatingDensity.coordinates (b i t) (θ t) y) hyphys)
      change ρ y * fderiv ℝ (scalar ε i Ψ)
        (a t, CenteredRotatingDensity.coordinates (b i t) (θ t) y)
        (deriv a t, u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y)) = _
      rw [hd, map_smul, smul_eq_mul]
      dsimp only [S, Q, W]
      ring
    · have hz : ρ y = 0 := hys hin
      simp only [M, S, Q, W, hz, zero_mul, mul_zero, add_zero]
  have hM : Integrable M volume := ((hS.add hQ).add hW).congr heq.symm
  have hback := (CenteredRotatingDensity.coordinates_symm_measurePreserving (b i t) (θ t)).integrable_comp_of_integrable hM
  have hbackEq (x : Plane) : M ((CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x) = H x := by
    simp only [M, H, ρ, CenteredRotatingDensity.density, Homeomorph.apply_symm_apply]
  have hH : Integrable H volume := hback.congr (Eventually.of_forall hbackEq)
  refine ⟨hH, ?_⟩
  change (∫ x : Plane, H x) = _
  calc
    _ = ∫ y : Plane, M y :=
      ((CenteredRotatingDensity.coordinates_measurePreserving (b i t) (θ t)).integral_comp
        (CenteredRotatingDensity.coordinates (b i t) (θ t)).toMeasurableEquiv.measurableEmbedding H).symm
    _ = ∫ y : Plane, S y + Q y + W y := integral_congr_ae heq
    _ = (∫ y : Plane, S y) + (∫ y : Plane, Q y) + ∫ y : Plane, W y := by
      rw [integral_add (f := fun y => S y + Q y) (hS.add hQ) hW, integral_add hS hQ]
    _ = _ := by rw [integral_const_mul]

end EulerLean.Patch.AdaptedRateIntegral
