import EulerLean.Patch.HighMomentInterpolation
import EulerLean.Patch.AdaptedSelfMomentIntegral

/-!
# Actual whole adapted nu24 self-interaction

Source: PDF page 79, the radial and correction self terms before (7.7).
The derivative of the original adapted power is split by genuine local
calculus. Actual singular integrability precedes the integral split.
The final source theorem discharges correction regularity, derivative
powers and radius comparability from the actual point/exterior stream,
on ONE radius chosen before all centers, strengths, phases and densities.
These are fixed-time spatial estimates, not transported moment laws.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedSelfInteraction

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedDerivativeBounds
  RadialSelfMomentKernel HighMomentInterpolation
open scoped ENNReal Topology

theorem contDiffAt_adaptedPower_of_correction {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hq : ContDiffAt ℝ 2 (correction P b θ ε Ω) y) :
    ContDiffAt ℝ 2 (adaptedPower P b θ ε Ω 12) y := by
  unfold adaptedPower
  exact ((contDiffAt_id.norm_sq ℝ).pow 12).mul
    (((contDiffAt_const (c := ((2 * 12 : ℕ) : ℝ))).mul hq).exp)

theorem contDiffAt_actualMomentCorrection {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hq : ContDiffAt ℝ 2 (correction P b θ ε Ω) y) :
    ContDiffAt ℝ 2 (actualMomentCorrection P b θ ε Ω 12) y := by
  change ContDiffAt ℝ 2 (fun z => adaptedPower P b θ ε Ω 12 z - ‖z‖ ^ (2 * 12)) y
  simpa only [pow_mul, id_eq] using
    (contDiffAt_adaptedPower_of_correction hq).sub ((contDiffAt_id.norm_sq ℝ).pow 12)

/-- Exact first derivative split, including the origin. -/
theorem fderiv_adaptedPower_apply {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hq : ContDiffAt ℝ 2 (correction P b θ ε Ω) y) (v : Plane) :
    fderiv ℝ (adaptedPower P b θ ε Ω 12) y v =
      24 * inner ℝ (‖y‖ ^ 22 • y) v + fderiv ℝ (actualMomentCorrection P b θ ε Ω 12) y v := by
  have hr : DifferentiableAt ℝ (radialPolynomial 12) y :=
    (contDiff_radialPolynomial 12).differentiable (by simp) y
  have hF := (contDiffAt_actualMomentCorrection hq).differentiableAt (by norm_num)
  have heq : adaptedPower P b θ ε Ω 12 = fun z =>
      radialPolynomial 12 z + actualMomentCorrection P b θ ε Ω 12 z := by
    funext z
    simp only [radialPolynomial, actualMomentCorrection, pow_mul]
    ring
  rw [heq, fderiv_fun_add hr hF, add_apply, fderiv_radialPolynomial]
  simp only [Nat.cast_ofNat, smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left]
  ring

/-- Both actual contributions are absolutely integrable before splitting
the derivative of the original adapted power. Outside the essential
support no global derivative regularity is required. -/
theorem self_integral_eq {μ P : Plane → ℝ} {b : Plane} {θ ε Ω R r : ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hRr : R < r) (hq : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 (correction P b θ ε Ω) x)
    (hmass : (∫ x : Plane, μ x) = 1) :
    Integrable (fun x : Plane => μ x * fderiv ℝ (adaptedPower P b θ ε Ω 12) x
      (canonicalVelocity μ x - kernel x)) volume ∧
      (∫ x : Plane, μ x * fderiv ℝ (adaptedPower P b θ ε Ω 12) x (canonicalVelocity μ x - kernel x)) =
        24 * (∫ x : Plane, μ x * inner ℝ (‖x‖ ^ 22 • x) (canonicalVelocity μ x - kernel x)) +
          ∫ x : Plane, μ x * fderiv ℝ (actualMomentCorrection P b θ ε Ω 12) x
            (canonicalVelocity μ x - kernel x) := by
  have hF := fun x hx => contDiffAt_actualMomentCorrection (hq x hx)
  have hcor := AdaptedSelfMomentIntegral.correction_integral_eq h1 hTop hs hRr hF hmass
  have hrad := radial_twentyFour_identity h1 hTop hs
  have heq : (fun x : Plane => μ x * fderiv ℝ (adaptedPower P b θ ε Ω 12) x
      (canonicalVelocity μ x - kernel x)) =ᵐ[volume]
      (fun x : Plane => 24 * (μ x * inner ℝ (‖x‖ ^ 22 • x) (canonicalVelocity μ x - kernel x)) +
        μ x * fderiv ℝ (actualMomentCorrection P b θ ε Ω 12) x (canonicalVelocity μ x - kernel x)) := by
    filter_upwards [hs] with x hx
    by_cases hin : x ∈ Metric.closedBall (0 : Plane) R
    · have hxr : ‖x‖ < r :=
        (show ‖x‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hin).trans_lt hRr
      rw [fderiv_adaptedPower_apply (hq x hxr)]
      ring
    · simp only [hx hin, zero_mul, mul_zero, add_zero]
  refine ⟨((hrad.1.const_mul 24).add hcor.1).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add (hrad.1.const_mul 24) hcor.1, integral_const_mul]

/-- Genuine local derivative hypotheses give the whole self bound;
the source specialization below derives these hypotheses from the
actual centered/rotated point and exterior streams. -/
theorem self_integral_bound {μ P : Plane → ℝ} {b : Plane} {θ ε Ω R r C : ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hC : 0 ≤ C)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hRr : R < r) (hq : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 (correction P b θ ε Ω) x)
    (hD : ∀ x : Plane, ‖x‖ < r → ‖fderiv ℝ (actualMomentCorrection P b θ ε Ω 12) x‖ ≤ C * ‖x‖ ^ 25)
    (hH : ∀ x : Plane, ‖x‖ < r → ‖iteratedFDeriv ℝ 2 (actualMomentCorrection P b θ ε Ω 12) x‖ ≤ C * ‖x‖ ^ 24)
    (hmass : (∫ x : Plane, μ x) = 1) :
    Integrable (fun x : Plane => μ x * fderiv ℝ (adaptedPower P b θ ε Ω 12) x
      (canonicalVelocity μ x - kernel x)) volume ∧
      |∫ x : Plane, μ x * fderiv ℝ (adaptedPower P b θ ε Ω 12) x (canonicalVelocity μ x - kernel x)| ≤
        (528 + 6 * C * R ^ 2) * radialMoment μ 1 * radialMoment μ 21 := by
  have hId := self_integral_eq h1 hTop hs hRr hq hmass
  refine ⟨hId.1, ?_⟩
  rw [hId.2]
  exact (abs_add_le _ _).trans ((add_le_add (radial_twentyFour_rate_bound h1 hTop hpos hs)
    (AdaptedSelfMomentIntegral.correction_integral_bound_radius h1 hTop hpos hC hs hRr
      (fun x hx => contDiffAt_actualMomentCorrection (hq x hx)) hD hH hmass)).trans_eq (by ring))

/-- Actual source self-interaction of the WHOLE rho24 power, with the
original signed circulation. The final hypotheses concern only genuine
point/exterior streams and the density. In particular no correction
kernel, derivative bound or adapted comparison is supplied as an oracle.
ONE radius and constant precede all source parameters and densities. -/
theorem source_uniform_self_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C > 0,
      ∀ (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (Ψ μ : Plane → ℝ) (θ Ω : ℝ),
        (∀ j, |strength j| = 1) →
        (∀ j, j ≠ i → ell ≤ ‖centers i - centers j‖) →
        (∀ x : Plane, ‖x - centers i‖ < 2 * r → ContDiffAt ℝ 2 Ψ x) →
        (∀ x : Plane, ‖x - centers i‖ < 2 * r → ‖secondDerivative Ψ x‖ ≤ A0) →
        |Ω| ≤ Ω0 → MemLp μ 1 volume → MemLp μ ⊤ volume →
        (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) → (∫ x : Plane, μ x) = 1 →
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (0 : Plane) R → μ x = 0) →
        let P := regularPointStream strength centers i Ψ
        Integrable (fun y : Plane => μ y * adaptedPower P (centers i) θ (strength i) Ω 12 y) volume ∧
          0 ≤ adaptedMoment μ P (centers i) θ (strength i) Ω ∧
          Integrable (fun y : Plane => μ y * fderiv ℝ (adaptedPower P (centers i) θ (strength i) Ω 12) y
            (strength i • (canonicalVelocity μ y - kernel y))) volume ∧
          |∫ y : Plane, μ y * fderiv ℝ (adaptedPower P (centers i) θ (strength i) Ω 12) y
            (strength i • (canonicalVelocity μ y - kernel y))| ≤
              C * Real.sqrt (radialMoment μ 2) *
                adaptedMoment μ P (centers i) θ (strength i) Ω ^ (7 / 8 : ℝ) := by
  obtain ⟨R0, hR0, hR0r, hR0ell, Cq, hCq, D, hD, hU⟩ :=
    UniformAdaptedBounds.source_uniform_spatial_bounds (ι := ι) (k := 12)
      hell hr hrsep hA0 hΩ0 (by norm_num)
  let R := min (R0 / 2) 1
  let C := (528 + 6 * D) * ((Real.exp 1) ^ 24) ^ (7 / 8 : ℝ)
  have hR : 0 < R := lt_min (half_pos hR0) (by norm_num)
  have hRR0 : R < R0 := (min_le_left _ _).trans_lt (half_lt_self hR0)
  have hRone : R ≤ 1 := min_le_right _ _
  refine ⟨R, hR, hRR0.le.trans hR0r, hRR0.le.trans hR0ell, C, by dsimp only [C]; positivity, ?_⟩
  intro strength centers i Ψ μ θ Ω hsign hsep hΨ hΨH hΩ h1 hTop hpos hmass hs
  let P := regularPointStream strength centers i Ψ
  have hq : ∀ y : Plane, ‖y‖ < R0 → ContDiffAt ℝ 2 (correction P (centers i) θ (strength i) Ω) y := by
    intro y hy
    exact (UniformAdaptedBounds.uniform_correction_bounds hell hr hrsep hsign i hsep hΨ hΨH θ Ω hΩ y
      (by linarith)).1
  have hDbound : ∀ y : Plane, ‖y‖ < R0 →
      ‖fderiv ℝ (actualMomentCorrection P (centers i) θ (strength i) Ω 12) y‖ ≤ D * ‖y‖ ^ 25 := by
    intro y hy
    exact (hU strength centers i Ψ θ Ω hsign hsep hΨ hΨH hΩ y hy).2.2.2.2.2.1
  have hHbound : ∀ y : Plane, ‖y‖ < R0 →
      ‖iteratedFDeriv ℝ 2 (actualMomentCorrection P (centers i) θ (strength i) Ω 12) y‖ ≤ D * ‖y‖ ^ 24 := by
    intro y hy
    exact (hU strength centers i Ψ θ Ω hsign hsep hΨ hΨH hΩ y hy).2.2.2.2.2.2.1
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hqc : ContinuousOn (correction P (centers i) θ (strength i) Ω) (Metric.closedBall (0 : Plane) R) := by
    intro y hy
    have hyn : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact (hq y (hyn.trans_lt hRR0)).continuousAt.continuousWithinAt
  have hcomp : ∀ y : Plane, ‖y‖ < R → ‖y‖ ≤ Real.exp 1 * radius P (centers i) θ (strength i) Ω y := by
    intro y hy
    have hlow := (hU strength centers i Ψ θ Ω hsign hsep hΨ hΨH hΩ y (hy.trans hRR0)).2.2.2.1
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have hm := mul_le_mul_of_nonneg_left hlow (Real.exp_pos 1).le
    simpa only [← mul_assoc, he, one_mul] using hm
  have hA := moment_twentyFour_le_adapted hTop hpos (Real.exp_pos 1).le hs hqc hcomp
  have hwhole := self_integral_bound h1 hTop hpos (zero_le_one.trans hD) hs' hRR0 hq hDbound hHbound hmass
  have hfirst := first_moment_le_sqrt_second h1 hTop hpos hmass hs'
  have h21 := moment_twentyOne_le h1 hTop hpos hmass hs'
  have hM1 : 0 ≤ radialMoment μ 1 := integral_nonneg_of_ae
    (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  have hM21 : 0 ≤ radialMoment μ 21 := integral_nonneg_of_ae
    (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  have hM24 : 0 ≤ radialMoment μ 24 := integral_nonneg_of_ae
    (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  have hcoeff : 528 + 6 * D * R ^ 2 ≤ 528 + 6 * D := by
    have hR2 : R ^ 2 ≤ 1 := by nlinarith
    nlinarith [show 0 ≤ D from zero_le_one.trans hD]
  have hbound : |∫ y : Plane, μ y * fderiv ℝ (adaptedPower P (centers i) θ (strength i) Ω 12) y
      (canonicalVelocity μ y - kernel y)| ≤
      C * Real.sqrt (radialMoment μ 2) * adaptedMoment μ P (centers i) θ (strength i) Ω ^ (7 / 8 : ℝ) := by
    calc
      _ ≤ (528 + 6 * D * R ^ 2) * radialMoment μ 1 * radialMoment μ 21 := hwhole.2
      _ ≤ (528 + 6 * D) * radialMoment μ 1 * radialMoment μ 21 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hM1) hM21
      _ ≤ (528 + 6 * D) * Real.sqrt (radialMoment μ 2) * radialMoment μ 24 ^ (7 / 8 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfirst (by positivity)) h21 hM21 (by positivity)
      _ ≤ (528 + 6 * D) * Real.sqrt (radialMoment μ 2) *
          ((Real.exp 1) ^ 24 * adaptedMoment μ P (centers i) θ (strength i) Ω) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM24 hA.2.2 (by norm_num)) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) hA.2.1]; dsimp only [C]; ring
  have heq : (fun y : Plane => μ y * fderiv ℝ (adaptedPower P (centers i) θ (strength i) Ω 12) y
      (strength i • (canonicalVelocity μ y - kernel y))) =
      fun y : Plane => strength i * (μ y * fderiv ℝ (adaptedPower P (centers i) θ (strength i) Ω 12) y
        (canonicalVelocity μ y - kernel y)) := by
    funext y
    simp only [map_smul, smul_eq_mul]
    ring
  refine ⟨hA.1, hA.2.1, ?_, ?_⟩
  · rw [heq]
    exact hwhole.1.const_mul (strength i)
  · rw [heq, integral_const_mul, abs_mul, hsign i, one_mul]
    exact hbound

end EulerLean.Patch.AdaptedSelfInteraction
