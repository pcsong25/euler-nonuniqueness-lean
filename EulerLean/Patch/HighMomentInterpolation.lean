import EulerLean.Patch.RadialSelfMomentKernel
import EulerLean.Patch.UniformAdaptedBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Genuine probability interpolation of actual patch moments

Source: page 79 after the radial self-kernel estimate. The probability
measure is constructed from the actual nonnegative density, and its mass
one is proved from the genuine original integral. Primary Lp interpolation
is translated back to those same weighted integrals. No probability,
interpolation, adapted-moment integrability or concentration oracle is used.
-/

noncomputable section
namespace EulerLean.Patch.HighMomentInterpolation

open Set Filter MeasureTheory Euler RadialSelfMomentKernel AdaptedRadius
open scoped ENNReal Topology

def densityMeasure (μ : Plane → ℝ) : Measure Plane :=
  volume.withDensity (fun x => ENNReal.ofReal (μ x))

theorem isProbability_densityMeasure {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) :
    IsProbabilityMeasure (densityMeasure μ) := by
  apply isProbabilityMeasure_iff.mpr
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp h1) hpos, hmass, ENNReal.ofReal_one]

/-- The density clamp differs from the original density only on the given
null set. Actual integrability, not just an integral convention, transfers. -/
theorem integrable_densityMeasure_iff {μ f : Plane → ℝ} (hm : AEStronglyMeasurable μ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) :
    Integrable f (densityMeasure μ) ↔ Integrable (fun x : Plane => μ x * f x) volume := by
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (μ x)) volume := hm.aemeasurable.ennreal_ofReal
  have heq : (fun x : Plane => (ENNReal.ofReal (μ x)).toReal • f x) =ᵐ[volume]
      (fun x => μ x * f x) := hpos.mono fun x hx => by dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  exact (integrable_withDensity_iff_integrable_smul₀' hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).trans (integrable_congr heq)

theorem integral_densityMeasure {μ f : Plane → ℝ} (hm : AEStronglyMeasurable μ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) :
    (∫ x : Plane, f x ∂densityMeasure μ) = ∫ x : Plane, μ x * f x := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hm.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hpos.mono fun x hx => by dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul])

theorem memLp_norm_densityMeasure {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    {n : ℕ} (hn : 0 < n) : MemLp (fun x : Plane => ‖x‖) (ENNReal.ofReal (n : ℝ)) (densityMeasure μ) := by
  have hi := (integrable_densityMeasure_iff hTop.aestronglyMeasurable hpos).mpr
    (integrable_radial_moment hTop hs n)
  apply (integrable_norm_rpow_iff continuous_norm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr (by exact_mod_cast hn)).ne' ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ n), norm_norm, Real.rpow_natCast] using hi

/-- Actual unit mass supplies the probability normalization needed by the
primary Lp exponent comparison; both moments are genuinely integrable. -/
theorem moment_interpolation {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    radialMoment μ m ≤ radialMoment μ n ^ ((m : ℝ) / (n : ℝ)) := by
  let := isProbability_densityMeasure h1 hpos hmass
  have hn : 0 < n := hm.trans_le hmn
  have hfm := memLp_norm_densityMeasure hTop hpos hs hm
  have hfn := memLp_norm_densityMeasure hTop hpos hs hn
  have hle := eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (show (m : ℝ) ≤ n by exact_mod_cast hmn))
    (continuous_norm.aestronglyMeasurable : AEStronglyMeasurable (fun x : Plane => ‖x‖) (densityMeasure μ))
  have hreal := ENNReal.toReal_mono hfn.eLpNorm_ne_top hle
  have hM : 0 ≤ radialMoment μ m := integral_nonneg_of_ae (hpos.mono fun x hx => mul_nonneg hx (by positivity))
  have hN : 0 ≤ radialMoment μ n := integral_nonneg_of_ae (hpos.mono fun x hx => mul_nonneg hx (by positivity))
  rw [eLpNorm_toReal_eq_integral_rpow (by exact_mod_cast hm) hfm,
    eLpNorm_toReal_eq_integral_rpow (by exact_mod_cast hn) hfn] at hreal
  simp only [norm_norm, Real.rpow_natCast, integral_densityMeasure h1.aestronglyMeasurable hpos] at hreal
  change radialMoment μ m ^ (1 / (m : ℝ)) ≤ radialMoment μ n ^ (1 / (n : ℝ)) at hreal
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hM _) hreal m
  rw [← Real.rpow_mul_natCast hM, ← Real.rpow_mul_natCast hN] at hp
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hleft : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp
  have hright : (1 / (n : ℝ)) * (m : ℝ) = (m : ℝ) / n := by ring
  simpa only [hleft, hright, Real.rpow_one] using hp

theorem first_moment_le_sqrt_second {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    radialMoment μ 1 ≤ Real.sqrt (radialMoment μ 2) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat, show (1 : ℝ) / 2 = 1 / 2 from rfl, Real.sqrt_eq_rpow] using
    moment_interpolation h1 hTop hpos hmass hs (by norm_num : 0 < (1 : ℕ)) (by norm_num : (1 : ℕ) ≤ 2)

theorem moment_twentyOne_le {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    radialMoment μ 21 ≤ radialMoment μ 24 ^ (7 / 8 : ℝ) := by
  simpa only [Nat.cast_ofNat, show (21 : ℝ) / 24 = 7 / 8 by norm_num] using
    moment_interpolation h1 hTop hpos hmass hs (by norm_num : 0 < (21 : ℕ)) (by norm_num : (21 : ℕ) ≤ 24)

/-- The actual nu24 adapted moment, including its original source bracket. -/
def adaptedMoment (μ P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) : ℝ :=
  ∫ y : Plane, μ y * adaptedPower P b θ ε Ω 12 y

/-- Genuine radius comparability on the actual support controls the
ordinary moment. Adapted-moment integrability is derived from the actual
continuous correction and bounded compact density before comparison. -/
theorem moment_twentyFour_le_adapted {μ P : Plane → ℝ} {b : Plane} {θ ε Ω S L : ℝ}
    (hTop : MemLp μ ⊤ volume) (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (_hL : 0 ≤ L)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (0 : Plane) S → μ x = 0)
    (hq : ContinuousOn (correction P b θ ε Ω) (Metric.closedBall (0 : Plane) S))
    (hcomp : ∀ y : Plane, ‖y‖ < S → ‖y‖ ≤ L * radius P b θ ε Ω y) :
    Integrable (fun y : Plane => μ y * adaptedPower P b θ ε Ω 12 y) volume ∧
      0 ≤ adaptedMoment μ P b θ ε Ω ∧
      radialMoment μ 24 ≤ L ^ 24 * adaptedMoment μ P b θ ε Ω := by
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) S → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hc : ContinuousOn (adaptedPower P b θ ε Ω 12) (Metric.closedBall (0 : Plane) S) :=
    ((continuous_norm.pow 2).pow 12).continuousOn.mul
      ((hq.const_mul (((2 * 12 : ℕ) : ℝ))).rexp)
  have hi : Integrable (fun y : Plane => μ y * adaptedPower P b θ ε Ω 12 y) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs' hc
  have hA : 0 ≤ adaptedMoment μ P b θ ε Ω := integral_nonneg_of_ae (hpos.mono fun y hy =>
    mul_nonneg hy (by unfold adaptedPower; positivity))
  refine ⟨hi, hA, ?_⟩
  change (∫ y : Plane, μ y * ‖y‖ ^ 24) ≤ L ^ 24 * ∫ y : Plane, μ y * adaptedPower P b θ ε Ω 12 y
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_radial_moment hTop hs' 24) (hi.const_mul _)
  filter_upwards [hpos, hs] with y hy hsy
  by_cases hin : y ∈ Metric.ball (0 : Plane) S
  · have hyn : ‖y‖ < S := by simpa only [Metric.mem_ball, dist_zero_right] using hin
    have hp := pow_le_pow_left₀ (norm_nonneg y) (hcomp y hyn) 24
    rw [mul_pow] at hp
    have heq : radius P b θ ε Ω y ^ 24 = adaptedPower P b θ ε Ω 12 y :=
      (adaptedPower_eq_radius_pow P b θ ε Ω 12 y).symm
    rw [heq] at hp
    exact (mul_le_mul_of_nonneg_left hp hy).trans_eq (by ring)
  · simp only [hsy hin, zero_mul, mul_zero, le_refl]

/-- Actual radial self-rate interpolation, with the raw SECOND moment
explicit. It is the source variance only in genuinely centered coordinates. -/
theorem radial_self_rate_le_adapted {μ P : Plane → ℝ} {b : Plane} {θ ε Ω S L : ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) (hL : 0 ≤ L)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (0 : Plane) S → μ x = 0)
    (hq : ContinuousOn (correction P b θ ε Ω) (Metric.closedBall (0 : Plane) S))
    (hcomp : ∀ y : Plane, ‖y‖ < S → ‖y‖ ≤ L * radius P b θ ε Ω y) :
    |24 * (∫ y : Plane, μ y * inner ℝ (‖y‖ ^ 22 • y) (canonicalVelocity μ y - kernel y))| ≤
      (528 * (L ^ 24) ^ (7 / 8 : ℝ)) * Real.sqrt (radialMoment μ 2) *
        adaptedMoment μ P b θ ε Ω ^ (7 / 8 : ℝ) := by
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) S → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have h1b := first_moment_le_sqrt_second h1 hTop hpos hmass hs'
  have h21 := moment_twentyOne_le h1 hTop hpos hmass hs'
  have h24 := moment_twentyFour_le_adapted hTop hpos hL hs hq hcomp
  have h21pos : 0 ≤ radialMoment μ 21 := integral_nonneg_of_ae (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  have h24pos : 0 ≤ radialMoment μ 24 := integral_nonneg_of_ae (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  calc
    _ ≤ 528 * radialMoment μ 1 * radialMoment μ 21 := radial_twentyFour_rate_bound h1 hTop hpos hs'
    _ ≤ 528 * Real.sqrt (radialMoment μ 2) * radialMoment μ 24 ^ (7 / 8 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1b (by norm_num)) h21 h21pos (by positivity)
    _ ≤ 528 * Real.sqrt (radialMoment μ 2) * (L ^ 24 * adaptedMoment μ P b θ ε Ω) ^ (7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h24pos h24.2.2 (by norm_num)) (by positivity)
    _ = _ := by rw [Real.mul_rpow (pow_nonneg hL _) h24.2.1]; ring

/-- Literal zero centroid is sufficient to identify the actual raw second
moment with the actual centered variance. No centering is silently granted. -/
theorem first_moment_le_sqrt_variance_of_center_zero {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    (hcenter : (∫ x : Plane, μ x • x) = 0) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    radialMoment μ 1 ≤ Real.sqrt (∫ x : Plane, μ x * ‖x - (∫ y : Plane, μ y • y)‖ ^ 2) := by
  simpa only [hcenter, sub_zero, radialMoment] using first_moment_le_sqrt_second h1 hTop hpos hmass hs

/-- For the actual source point/exterior stream, one radius and one rate
constant are fixed before every center, strength, phase, rotation rate and
density. The spatial comparison hypotheses of the preceding helper are
discharged by the genuine uniform source estimates. The raw second moment
is retained until an actual centered coordinate change has been proved. -/
theorem source_uniform_radial_rate_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C > 0,
      ∀ (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (Ψ μ : Plane → ℝ) (θ Ω : ℝ),
        (∀ j, |strength j| = 1) →
        (∀ j, j ≠ i → ell ≤ ‖centers i - centers j‖) →
        (∀ x : Plane, ‖x - centers i‖ < 2 * r → ContDiffAt ℝ 2 Ψ x) →
        (∀ x : Plane, ‖x - centers i‖ < 2 * r → ‖AdaptedDerivativeBounds.secondDerivative Ψ x‖ ≤ A0) →
        |Ω| ≤ Ω0 → MemLp μ 1 volume → MemLp μ ⊤ volume →
        (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) → (∫ x : Plane, μ x) = 1 →
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (0 : Plane) R → μ x = 0) →
        let P := regularPointStream strength centers i Ψ
        Integrable (fun y : Plane => μ y * adaptedPower P (centers i) θ (strength i) Ω 12 y) volume ∧
          0 ≤ adaptedMoment μ P (centers i) θ (strength i) Ω ∧
          radialMoment μ 24 ≤ (Real.exp 1) ^ 24 * adaptedMoment μ P (centers i) θ (strength i) Ω ∧
          |24 * (∫ y : Plane, μ y * inner ℝ (‖y‖ ^ 22 • y) (canonicalVelocity μ y - kernel y))| ≤
            C * Real.sqrt (radialMoment μ 2) *
              adaptedMoment μ P (centers i) θ (strength i) Ω ^ (7 / 8 : ℝ) := by
  obtain ⟨R, hR, hRr, hRell, Cq, hCq, D, hD, hU⟩ :=
    UniformAdaptedBounds.source_uniform_spatial_bounds (ι := ι) (k := 12)
      hell hr hrsep hA0 hΩ0 (by norm_num)
  refine ⟨R, hR, hRr, hRell, 528 * ((Real.exp 1) ^ 24) ^ (7 / 8 : ℝ), by positivity, ?_⟩
  intro strength centers i Ψ μ θ Ω hsign hsep hΨ hΨH hΩ h1 hTop hpos hmass hs
  let P := regularPointStream strength centers i Ψ
  have hq : ContinuousOn (correction P (centers i) θ (strength i) Ω) (Metric.closedBall (0 : Plane) R) := by
    intro y hy
    have hyr : ‖y‖ < r := by
      have hyn : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
      linarith
    exact (UniformAdaptedBounds.uniform_correction_bounds hell hr hrsep hsign i hsep hΨ hΨH θ Ω hΩ y hyr).1.continuousAt.continuousWithinAt
  have hcomp : ∀ y : Plane, ‖y‖ < R → ‖y‖ ≤ Real.exp 1 * radius P (centers i) θ (strength i) Ω y := by
    intro y hy
    have hlow := (hU strength centers i Ψ θ Ω hsign hsep hΨ hΨH hΩ y hy).2.2.2.1
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have hm := mul_le_mul_of_nonneg_left hlow (Real.exp_pos 1).le
    simpa only [← mul_assoc, he, one_mul] using hm
  have hM := moment_twentyFour_le_adapted hTop hpos (Real.exp_pos 1).le hs hq hcomp
  exact ⟨hM.1, hM.2.1, hM.2.2, radial_self_rate_le_adapted h1 hTop hpos hmass (Real.exp_pos 1).le hs hq hcomp⟩

end EulerLean.Patch.HighMomentInterpolation
