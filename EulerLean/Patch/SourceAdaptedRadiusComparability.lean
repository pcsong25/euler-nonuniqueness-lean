import EulerLean.Patch.SupportRadiusMaterialRate
import EulerLean.Patch.UniformAdaptedBounds
import EulerLean.Patch.ActualAdaptedTimeBounds

/-!
# Actual uniform source radius comparability on closed stopped balls

Source: (7.5)--(7.6) and the stopped support argument on PDF pp.78--80.
The global smooth scalar is the actual constructed stream. Its stream
identity and the actual velocity-gradient bound are required only on
the moving r balls. Analytic radius r/2 therefore uses no larger tube.
The final radius is halved once more to cover the CLOSED stopped ball.
One radius, and the literal constants exp(-1),exp(1), precede all source
parameters, centers, phases, times and fields. No density, transport,
moment, temporal cost or radius-comparison hypothesis is needed.
-/

noncomputable section
namespace EulerLean.Patch.SourceAdaptedRadiusComparability

open Set Filter Euler AdaptedRadius AdaptedDerivativeBounds AdaptedParameterScalar
  SupportRadiusMaterialRate UniformAdaptedBounds
open scoped Topology

private theorem differentiableAt_of_stream {P : ℝ × Plane → ℝ}
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) {V : Plane → Plane} {t : ℝ} {S : Set Plane}
    (hS : IsOpen S) (hstream : ∀ y ∈ S, perp (gradient (fun z : Plane => P (t, z)) y) = V y)
    {x : Plane} (hx : x ∈ S) : DifferentiableAt ℝ V x := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z : Plane => P (t, z)) :=
    hP.comp (contDiff_const.prodMk contDiff_id)
  have hFD := (contDiff_infty_iff_fderiv.mp hs).2
  have hgrad : ContDiff ℝ (⊤ : ℕ∞) (gradient (fun z : Plane => P (t, z))) := by
    convert!
      (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearMap.contDiff.comp hFD
      using 1
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun y => perp (gradient (fun z : Plane => P (t, z)) y)) :=
    quarterTurn.toContinuousLinearMap.contDiff.comp hgrad
  apply (hp.differentiable (by simp) x).congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds hx] with y hy
  exact (hstream y hy).symm

theorem exists_radius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r ell C0 : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) :
    ∃ R > 0, R ≤ r / 4 ∧ R ≤ ell / 32 ∧
      ∀ (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane) (P : ℝ × Plane → ℝ)
        (θ Ω A : ℝ → ℝ) (T : ℝ),
        (∀ i, |ε i| = 1) → ContDiff ℝ (⊤ : ℕ∞) P →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - b i t‖ < r →
          perp (gradient (fun z : Plane => P (t, z)) x) = V t x) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - b i t‖ < r → ‖fderiv ℝ (V t) x‖ ≤ A t) →
        (∀ t ∈ Icc (0 : ℝ) T, A t ≤ C0) →
        (∀ t ∈ Icc (0 : ℝ) T, |Ω t| ≤ C0) →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - b i t‖ ≤ R →
          let a := parameterPath b θ Ω
          let ρ := physicalRadius ε i P (a t, x)
          Real.exp (-1) * ‖x - b i t‖ ≤ ρ ∧ ρ ≤ Real.exp 1 * ‖x - b i t‖ := by
  obtain ⟨Ru, hRu, hRur, hRuell, Cq, hCq, D, hD, hUniform⟩ :=
    source_uniform_spatial_bounds (ι := ι) (k := 12) hell (half_pos hr)
      (by linarith : r / 2 ≤ ell / 16) hC0 hC0 (by norm_num)
  let R := Ru / 2
  refine ⟨R, half_pos hRu, by dsimp only [R]; linarith, by dsimp only [R]; linarith, ?_⟩
  intro ε b V P θ Ω A T hε hP hsep hstream hDV hAle hΩ t ht i x hx
  let y := inverseFramePoint i (parameterPath b θ Ω t) x
  have hnorm : ‖y‖ = ‖x - b i t‖ := CenteredRotatingDensity.norm_coordinates_symm _ _ _
  have hy : ‖y‖ < Ru := by rw [hnorm]; dsimp only [R] at hx; linarith
  have hΨ2 (z : Plane) (_ : ‖z - b i t‖ < 2 * (r / 2)) : ContDiffAt ℝ 2 (fun w => P (t, w)) z :=
    (hP.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hstreamBall : ∀ z ∈ Metric.ball (b i t) r,
      perp (gradient (fun w : Plane => P (t, w)) z) = V t z := by
    intro z hz
    exact hstream t ht i z (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
  have hΨH (z : Plane) (hz : ‖z - b i t‖ < 2 * (r / 2)) :
      ‖secondDerivative (fun w : Plane => P (t, w)) z‖ ≤ C0 := by
    have hzr : ‖z - b i t‖ < r := by linarith
    have hz' : z ∈ Metric.ball (b i t) r := Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hzr)
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball hstreamBall hz'
      (differentiableAt_of_stream hP Metric.isOpen_ball hstreamBall hz')]
    exact (hDV t ht i z (by simpa only [Metric.mem_ball, dist_eq_norm] using hz')).trans (hAle t ht)
  have hc := hUniform ε (fun j => b j t) i (fun z => P (t, z)) (θ t) (Ω t) hε (hsep t ht i)
    hΨ2 hΨH (hΩ t ht) y hy
  have hback : AdaptedRateDecomposition.framePoint i (parameterPath b θ Ω t) y = x :=
    Homeomorph.apply_symm_apply _ _
  have hρ := physicalRadius_framePoint ε i P (parameterPath b θ Ω t) y
  rw [hback] at hρ
  change Real.exp (-1) * ‖x - b i t‖ ≤ physicalRadius ε i P (parameterPath b θ Ω t, x) ∧
    physicalRadius ε i P (parameterPath b θ Ω t, x) ≤ Real.exp 1 * ‖x - b i t‖
  rw [hρ]
  change Real.exp (-1) * ‖x - b i t‖ ≤
      radius (regularPointStream ε (fun j => b j t) i (fun z => P (t, z))) (b i t) (θ t) (ε i) (Ω t) y ∧
    radius (regularPointStream ε (fun j => b j t) i (fun z => P (t, z))) (b i t) (θ t) (ε i) (Ω t) y ≤
      Real.exp 1 * ‖x - b i t‖
  rw [← hnorm]
  exact ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩

end EulerLean.Patch.SourceAdaptedRadiusComparability
