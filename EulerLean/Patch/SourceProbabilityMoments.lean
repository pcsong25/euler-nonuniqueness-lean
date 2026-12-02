import EulerLean.Patch.SpatialDensityMoments
import EulerLean.Patch.CenteredDensityEstimate
import EulerLean.Euler.SpatialLpScaling

/-!
# Actual compact probability moments for source normalization (3.11)

The probability component is exactly density d 1 mu, with no circulation
division. An actual finite AE carrier and MemLp infinity supply genuine
physical weighted integrability before the existing two-dimensional Haar
substitution gives the actual centroid and centered moment identities.
No desired moment, normalized centering, transport or time law is input.
-/

noncomputable section
namespace EulerLean.Patch.SourceProbabilityMoments
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic
open scoped ENNReal

theorem carrier {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ} {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0) :
    ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (d⁻¹ • b) (R/d) → density d 1 μ y = 0 := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae hs]
    with y hy
  intro hout
  have hnot : d • y ∉ Metric.closedBall b R := by
    intro hin
    apply hout
    have hdist : ‖d • y - b‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hin
    have he : d • y - b = d • (y - d⁻¹ • b) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg hd.le] at hdist
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (le_div_iff₀ hd).2 (by simpa only [mul_comm] using hdist)
  simp only [density, hy hnot, mul_zero]

theorem probability {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1) {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0) :
    MemLp (density d 1 μ) 1 volume ∧ MemLp (density d 1 μ) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ density d 1 μ y) ∧
      (∫ y : Plane, density d 1 μ y) = 1 ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (d⁻¹ • b) (R/d) → density d 1 μ y = 0) := by
  refine ⟨SpatialLpScaling.memLp_density hd 1 h1, SpatialLpScaling.memLp_density hd 1 hTop,
    ?_, ?_, carrier hd hs⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae hpos]
      with y hy
    exact mul_nonneg (by positivity : 0 ≤ d^2/1) hy
  · simpa only [inv_one, one_mul, hmass] using
      (integral_density hd 1 (memLp_one_iff_integrable.mp h1)).2

/-- The actual first moment is finite from the carrier, not a supplied identity. -/
theorem centroid {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (hTop : MemLp μ ⊤ volume) {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0) :
    Integrable (fun x : Plane => μ x • x) volume ∧
      Integrable (fun y : Plane => density d 1 μ y • y) volume ∧
      center (density d 1 μ) = d⁻¹ • center μ := by
  have hFirst : Integrable (fun x : Plane => μ x • x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs continuousOn_id
  exact ⟨hFirst, SpatialDensityMoments.first_moment hd hFirst⟩

/-- The finite carrier derives BOTH weighted rows before any scaling identity. -/
theorem centered_moment {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (hTop : MemLp μ ⊤ volume) {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (k : ℕ) :
    Integrable (fun x : Plane => μ x • x) volume ∧
      Integrable (fun y : Plane => density d 1 μ y • y) volume ∧
      center (density d 1 μ) = d⁻¹ • center μ ∧
      Integrable (fun x : Plane => μ x * ‖x - center μ‖^k) volume ∧
      Integrable (fun y : Plane => density d 1 μ y * ‖y - center (density d 1 μ)‖^k) volume ∧
      (∫ y : Plane, density d 1 μ y * ‖y - center (density d 1 μ)‖^k) =
        (d⁻¹)^k * ∫ x : Plane, μ x * ‖x - center μ‖^k ∧
      0 ≤ (∫ x : Plane, μ x * ‖x - center μ‖^k) ∧
      0 ≤ (∫ y : Plane, density d 1 μ y * ‖y - center (density d 1 μ)‖^k) := by
  have hF := centroid hd hTop hs
  have hMoment : Integrable (fun x : Plane => μ x * ‖x - center μ‖^k) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs
      (((continuous_id.sub continuous_const).norm.pow k).continuousOn)
  have hM := SpatialDensityMoments.centered_moment hd hF.1 k hMoment
  have hsign : 0 ≤ (∫ x : Plane, μ x * ‖x - center μ‖^k) := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with x hx
    exact mul_nonneg hx (pow_nonneg (norm_nonneg _) _)
  refine ⟨hF.1, hF.2.1, hF.2.2, hMoment, hM.1, hM.2, hsign, ?_⟩
  rw [hM.2]
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hd.le) _) hsign

/-- Actual variance and physical moment24, without weighted-I premises. -/
theorem variance_and_twentyFourth {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (hTop : MemLp μ ⊤ volume) {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) :
    Integrable (fun x : Plane => μ x * ‖x - center μ‖^2) volume ∧
      Integrable (fun y : Plane => density d 1 μ y * ‖y - center (density d 1 μ)‖^2) volume ∧
      variance (density d 1 μ) = (d⁻¹)^2 * variance μ ∧
      0 ≤ variance μ ∧ 0 ≤ variance (density d 1 μ) ∧
      Integrable (fun x : Plane => μ x * ‖x - center μ‖^24) volume ∧
      Integrable (fun y : Plane => density d 1 μ y * ‖y - center (density d 1 μ)‖^24) volume ∧
      (∫ y : Plane, density d 1 μ y * ‖y - center (density d 1 μ)‖^24) =
        (d⁻¹)^24 * ∫ x : Plane, μ x * ‖x - center μ‖^24 ∧
      0 ≤ (∫ x : Plane, μ x * ‖x - center μ‖^24) ∧
      0 ≤ (∫ y : Plane, density d 1 μ y * ‖y - center (density d 1 μ)‖^24) := by
  have h2 := centered_moment hd hTop hs hpos 2
  have h24 := centered_moment hd hTop hs hpos 24
  exact ⟨h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2, h24.2.2.2.1, h24.2.2.2.2.1, h24.2.2.2.2.2.1,
    h24.2.2.2.2.2.2.1, h24.2.2.2.2.2.2.2⟩

end EulerLean.Patch.SourceProbabilityMoments
