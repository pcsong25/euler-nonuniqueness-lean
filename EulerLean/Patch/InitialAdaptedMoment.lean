import EulerLean.Patch.HighMomentInterpolation
import EulerLean.Patch.CenteredRotatingDensity

/-!
# Initial adapted moment from the actual physical moment

Source: the initial condition used in (7.7)--(7.8), PDF page 79. One
radius is chosen before all centers, signs, phases and densities. The
actual radius comparison bounds the genuine adapted moment by the
physical centered moment24 after an actual volume-preserving change of
coordinates. The eighth-root initial estimate is derived, not assumed.
-/

noncomputable section
namespace EulerLean.Patch.InitialAdaptedMoment

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedDerivativeBounds
  HighMomentInterpolation UniformAdaptedBounds CorrectedEnergyStatic
open scoped ENNReal Topology

theorem eighth_root_le {m M Cinit η spre : ℝ} (hm : 0 ≤ m) (hCinit : 0 ≤ Cinit)
    (hη : 0 < η) (hpre : 0 ≤ spre)
    (hcomp : m ≤ (Real.exp 1) ^ 24 * M)
    (hM : M ≤ Cinit * (η * (1 + spre)) ^ 8) :
    m ^ (1 / 8 : ℝ) ≤ ((Real.exp 1) ^ 24 * Cinit) ^ (1 / 8 : ℝ) * η * (1 + spre) := by
  have he : 0 ≤ (Real.exp 1) ^ 24 := by positivity
  have hb : m ≤ ((Real.exp 1) ^ 24 * Cinit) * (η * (1 + spre)) ^ 8 :=
    (hcomp.trans (mul_le_mul_of_nonneg_left hM he)).trans_eq (by ring)
  have hh := Real.rpow_le_rpow hm hb (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hp : ((η * (1 + spre)) ^ 8) ^ (1 / 8 : ℝ) = η * (1 + spre) := by
    convert Real.pow_rpow_inv_natCast (n := 8)
      (show 0 ≤ η * (1 + spre) by positivity) (by norm_num) using 1
    norm_num
  rw [Real.mul_rpow (mul_nonneg he hCinit) (by positivity), hp] at hh
  simpa only [mul_assoc] using hh

/-- The same fixed uniform radius works before every initial patch,
angle, circulation and raw moment scale. Centers are the genuine
unit-mass first moments of the actual physical densities. -/
theorem source_uniform_initial_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ R ≤ 1 ∧
      ∀ (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) (Ψ : Plane → ℝ) (θ Ω : ℝ),
        (∀ j, |ε j| = 1) →
        (∀ j, j ≠ i → ell ≤ ‖center (μ i) - center (μ j)‖) →
        (∀ x : Plane, ‖x - center (μ i)‖ < 2 * r → ContDiffAt ℝ 2 Ψ x) →
        (∀ x : Plane, ‖x - center (μ i)‖ < 2 * r → ‖secondDerivative Ψ x‖ ≤ A0) → |Ω| ≤ Ω0 →
        (∀ j, MemLp (μ j) 1 volume) → (∀ j, MemLp (μ j) ⊤ volume) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j x) →
        (∀ j, (∫ x : Plane, μ j x) = 1) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center (μ j)) R → μ j x = 0) →
        let ν := CenteredRotatingDensity.density (μ i) (center (μ i)) θ
        let P := regularPointStream ε (fun j => center (μ j)) i Ψ
        MemLp ν 1 volume ∧ MemLp ν ⊤ volume ∧
          (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν y) ∧ (∫ y : Plane, ν y) = 1 ∧
          Integrable (fun y : Plane => ν y * adaptedPower P (center (μ i)) θ (ε i) Ω 12 y) volume ∧
          0 ≤ adaptedMoment ν P (center (μ i)) θ (ε i) Ω ∧
          adaptedMoment ν P (center (μ i)) θ (ε i) Ω ≤
            (Real.exp 1) ^ 24 * (∫ x : Plane, μ i x * ‖x - center (μ i)‖ ^ 24) ∧
          ∀ η spre Cinit : ℝ, 0 < η → 0 ≤ spre → 0 ≤ Cinit →
            (∫ x : Plane, μ i x * ‖x - center (μ i)‖ ^ 24) ≤ Cinit * (η * (1 + spre)) ^ 8 →
            adaptedMoment ν P (center (μ i)) θ (ε i) Ω ^ (1 / 8 : ℝ) ≤
              ((Real.exp 1) ^ 24 * Cinit) ^ (1 / 8 : ℝ) * η * (1 + spre) := by
  obtain ⟨R0, hR0, hR0r, hR0ell, C, hC, D, hD, hU⟩ :=
    source_uniform_spatial_bounds (ι := ι) (k := 12) hell hr hrsep hA0 hΩ0 (by norm_num)
  let S := min R0 1
  let R := S / 2
  have hS : 0 < S := lt_min hR0 (by norm_num)
  have hR : 0 < R := half_pos hS
  have hRS : R < S := half_lt_self hS
  have hRR0 : R < R0 := hRS.trans_le (min_le_left _ _)
  refine ⟨R, hR, hRR0.le.trans hR0r, hRR0.le.trans hR0ell,
    hRS.le.trans (min_le_right _ _), ?_⟩
  intro ε μ i Ψ θ Ω hε hsep hΨ hΨH hΩ h1 hTop hpos hmass hs
  let ν := CenteredRotatingDensity.density (μ i) (center (μ i)) θ
  let P := regularPointStream ε (fun j => center (μ j)) i Ψ
  have hν1 : MemLp ν 1 volume := (CenteredRotatingDensity.memLp_density_iff _ _ _ _).mpr (h1 i)
  have hνTop : MemLp ν ⊤ volume := (CenteredRotatingDensity.memLp_density_iff _ _ _ _).mpr (hTop i)
  have hνpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν y :=
    (CenteredRotatingDensity.coordinates_measurePreserving (center (μ i)) θ).quasiMeasurePreserving.ae (hpos i)
  have hνmass := (CenteredRotatingDensity.mass_one (h1 i) (hmass i) (center (μ i)) θ).2
  have hνs := CenteredRotatingDensity.ae_support_closedBall (hs i) θ
  have hFc : ContinuousOn (adaptedPower P (center (μ i)) θ (ε i) Ω 12) (Metric.closedBall (0 : Plane) R) := by
    intro y hy
    have hyn : ‖y‖ < r :=
      (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt
        (hRR0.trans_le (hR0r.trans (by linarith)))
    have hq := (uniform_correction_bounds (centers := fun j => center (μ j)) (Ψ := Ψ)
      (A0 := A0) (Ω0 := Ω0) hell hr hrsep hε i hsep hΨ hΨH θ Ω hΩ y hyn).1
    exact (((contDiffAt_id.norm_sq ℝ).pow 12).mul
      ((contDiffAt_const (c := ((2 * 12 : ℕ) : ℝ))).mul hq).exp).continuousAt.continuousWithinAt
  have hi : Integrable (fun y : Plane => ν y * adaptedPower P (center (μ i)) θ (ε i) Ω 12 y) volume :=
    CenteredDensityEstimate.integrable_weighted hνTop hνs hFc
  have hm : 0 ≤ adaptedMoment ν P (center (μ i)) θ (ε i) Ω :=
    integral_nonneg_of_ae (hνpos.mono fun y hy => mul_nonneg hy (by unfold adaptedPower; positivity))
  have hrad := CenteredRotatingDensity.radialMoment_eq_centered (hTop i) (hs i) (center (μ i)) θ 24
  have hle : adaptedMoment ν P (center (μ i)) θ (ε i) Ω ≤ (Real.exp 1) ^ 24 * RadialSelfMomentKernel.radialMoment ν 24 := by
    change (∫ y : Plane, ν y * adaptedPower P (center (μ i)) θ (ε i) Ω 12 y) ≤
      (Real.exp 1) ^ 24 * ∫ y : Plane, ν y * ‖y‖ ^ 24
    rw [← integral_const_mul]
    apply integral_mono_ae hi (hrad.1.const_mul _)
    filter_upwards [hνpos, hνs] with y hy hsy
    by_cases hin : y ∈ Metric.closedBall (0 : Plane) R
    · have hyn : ‖y‖ < R0 :=
        (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hin).trans_lt hRR0
      have hu := (hU ε (fun j => center (μ j)) i Ψ θ Ω hε hsep hΨ hΨH hΩ y hyn).2.2.2.2.1
      have hpow := pow_le_pow_left₀ (by unfold radius; positivity) hu 24
      rw [mul_pow] at hpow
      have hp : adaptedPower P (center (μ i)) θ (ε i) Ω 12 y ≤ (Real.exp 1) ^ 24 * ‖y‖ ^ 24 := by
        rw [adaptedPower_eq_radius_pow]
        exact hpow
      exact (mul_le_mul_of_nonneg_left hp hy).trans_eq (by ring)
    · have hz : ν y = 0 := hsy hin
      change ν y * adaptedPower P (center (μ i)) θ (ε i) Ω 12 y ≤ (Real.exp 1) ^ 24 * (ν y * ‖y‖ ^ 24)
      simp only [hz, zero_mul, mul_zero, le_refl]
  have hphysical : adaptedMoment ν P (center (μ i)) θ (ε i) Ω ≤
      (Real.exp 1) ^ 24 * (∫ x : Plane, μ i x * ‖x - center (μ i)‖ ^ 24) := by
    exact hle.trans_eq (congrArg (fun z : ℝ => (Real.exp 1) ^ 24 * z) hrad.2)
  refine ⟨hν1, hνTop, hνpos, hνmass, hi, hm, hphysical, ?_⟩
  intro η spre Cinit hη hpre hCinit hM
  exact eighth_root_le hm hCinit hη hpre hphysical hM

end EulerLean.Patch.InitialAdaptedMoment
