import EulerLean.Euler.CanonicalSpatialRescaling
import EulerLean.Patch.CorrectedEnergyStatic

/-!
# Actual probability-density moments under the spatial scale (3.11)

Source: PDF page 23. The component probability density is literally
`CanonicalSpatialRescaling.density d 1 μ`, with factor d² and no division
by circulation. The actual two-dimensional Lebesgue change of variables
preserves mass, scales the first moment by d⁻¹, and scales every natural
centered moment of order k by (d⁻¹)^k. In particular variance and moment24
have the required powers d⁻² and d⁻²⁴.

Each change of variables starts with a genuine physical weighted L1
certificate and proves normalized weighted integrability before the
integral identity. Centers are the actual first integrals, not prescribed
parameters. Unit mass, positivity, compact support and any time/PDE law
are unnecessary for these linear spatial identities.
-/

noncomputable section
namespace EulerLean.Patch.SpatialDensityMoments

open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic

/-- Genuine probability-density change of variables for an arbitrary
complete Banach-valued physical weight. The Jacobian is exactly d². -/
theorem weighted_integral_comp_dilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d : ℝ} (hd : 0 < d)
    (μ : Plane → ℝ) (F : Plane → E)
    (hI : Integrable (fun x : Plane => μ x • F x) volume) :
    Integrable (fun y : Plane => density d 1 μ y • F (d • y)) volume ∧
      (∫ y : Plane, density d 1 μ y • F (d • y)) = ∫ x : Plane, μ x • F x := by
  have heq (y : Plane) : density d 1 μ y • F (d • y) =
      d ^ 2 • (μ (d • y) • F (d • y)) := by
    simp only [density, div_one, smul_smul]
  have hi : Integrable (fun y : Plane => d ^ 2 • (μ (d • y) • F (d • y))) volume :=
    (hI.comp_smul hd.ne').smul (d ^ 2)
  refine ⟨hi.congr (Eventually.of_forall fun y => (heq y).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall heq), integral_smul]
  have hc := (volume : Measure Plane).integral_comp_smul_of_nonneg
    (fun x : Plane => μ x • F x) d (hR := hd.le)
  rw [Complex.finrank_real_complex] at hc
  rw [hc, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hd.ne'), one_smul]

/-- The actual first moment scales linearly even without a unit-mass
premise. Both its physical and normalized integrals are genuinely finite. -/
theorem first_moment {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (hI : Integrable (fun x : Plane => μ x • x) volume) :
    Integrable (fun y : Plane => density d 1 μ y • y) volume ∧
      center (density d 1 μ) = d⁻¹ • center μ := by
  have h := weighted_integral_comp_dilation hd μ id hI
  have heq (y : Plane) : density d 1 μ y • y =
      d⁻¹ • (density d 1 μ y • (d • y)) := by
    symm
    rw [smul_comm (density d 1 μ y) d, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  refine ⟨(h.1.smul d⁻¹).congr (Eventually.of_forall fun y => (heq y).symm), ?_⟩
  change (∫ y : Plane, density d 1 μ y • y) = d⁻¹ • ∫ x : Plane, μ x • x
  rw [integral_congr_ae (Eventually.of_forall heq), integral_smul]
  congr 1
  simpa only [id_eq] using h.2

/-- Every natural moment about a genuine physical point b scales by
(d⁻¹)^k about its actual coordinate image d⁻¹ b, including k=0. -/
theorem moment_about {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ} (b : Plane) (k : ℕ)
    (hI : Integrable (fun x : Plane => μ x * ‖x - b‖ ^ k) volume) :
    Integrable (fun y : Plane => density d 1 μ y * ‖y - d⁻¹ • b‖ ^ k) volume ∧
      (∫ y : Plane, density d 1 μ y * ‖y - d⁻¹ • b‖ ^ k) =
        (d⁻¹) ^ k * ∫ x : Plane, μ x * ‖x - b‖ ^ k := by
  have hw := weighted_integral_comp_dilation hd μ (fun x : Plane => ‖x - b‖ ^ k)
    (by simpa only [smul_eq_mul] using hI)
  have hn (y : Plane) : ‖y - d⁻¹ • b‖ = d⁻¹ * ‖d • y - b‖ := by
    have he : y - d⁻¹ • b = d⁻¹ • (d • y - b) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  have heq (y : Plane) : density d 1 μ y * ‖y - d⁻¹ • b‖ ^ k =
      (d⁻¹) ^ k * (density d 1 μ y * ‖d • y - b‖ ^ k) := by
    rw [hn, mul_pow]
    ring
  have hi : Integrable (fun y : Plane => density d 1 μ y * ‖d • y - b‖ ^ k) volume := by
    simpa only [smul_eq_mul] using hw.1
  refine ⟨(hi.const_mul ((d⁻¹) ^ k)).congr (Eventually.of_forall fun y => (heq y).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall heq), integral_const_mul]
  congr 1
  simpa only [smul_eq_mul] using hw.2

/-- The center of the normalized density is the one DERIVED from its
actual first moment, so no normalized-centering assumption is added. -/
theorem centered_moment {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (hFirst : Integrable (fun x : Plane => μ x • x) volume) (k : ℕ)
    (hI : Integrable (fun x : Plane => μ x * ‖x - center μ‖ ^ k) volume) :
    Integrable (fun y : Plane => density d 1 μ y * ‖y - center (density d 1 μ)‖ ^ k) volume ∧
      (∫ y : Plane, density d 1 μ y * ‖y - center (density d 1 μ)‖ ^ k) =
        (d⁻¹) ^ k * ∫ x : Plane, μ x * ‖x - center μ‖ ^ k := by
  rw [(first_moment hd hFirst).2]
  exact moment_about hd (center μ) k hI

theorem variance {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (hFirst : Integrable (fun x : Plane => μ x • x) volume)
    (hI : Integrable (fun x : Plane => μ x * ‖x - center μ‖ ^ 2) volume) :
    Integrable (fun y : Plane => density d 1 μ y * ‖y - center (density d 1 μ)‖ ^ 2) volume ∧
      CorrectedEnergyStatic.variance (density d 1 μ) = (d⁻¹) ^ 2 * CorrectedEnergyStatic.variance μ :=
  centered_moment hd hFirst 2 hI

theorem twentyFourth_moment {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (hFirst : Integrable (fun x : Plane => μ x • x) volume)
    (hI : Integrable (fun x : Plane => μ x * ‖x - center μ‖ ^ 24) volume) :
    Integrable (fun y : Plane => density d 1 μ y * ‖y - center (density d 1 μ)‖ ^ 24) volume ∧
      (∫ y : Plane, density d 1 μ y * ‖y - center (density d 1 μ)‖ ^ 24) =
        (d⁻¹) ^ 24 * ∫ x : Plane, μ x * ‖x - center μ‖ ^ 24 :=
  centered_moment hd hFirst 24 hI

end EulerLean.Patch.SpatialDensityMoments
