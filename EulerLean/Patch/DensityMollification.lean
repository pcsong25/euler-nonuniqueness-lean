import EulerLean.Euler.MollifierApproximation
import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Genuine smooth compact approximations with the same density height

The kernels are exactly `Euler.MollifierApproximation.mollifier`, with
outer radius `1/(n+1)` and inner radius half as large. The datum is the
original real representative, with only AE bounds and AE compact support.
Genuine pointwise/product integrability precedes averaging and Fubini.
One support ball works before all indices; mass and the exact height are
preserved. Primary Lebesgue differentiation and actual L1 domination give
convergence, with no assumed approximate-identity or rearrangement result.
-/

noncomputable section

namespace EulerLean.Patch.DensityMollification

open Set Filter MeasureTheory ContinuousLinearMap Euler MollifierApproximation
open scoped ENNReal Topology Convolution

def density (μ : Plane → ℝ) (n : ℕ) : Plane → ℝ :=
  mollifier n ⋆[lsmul ℝ ℝ, volume] μ

theorem integrable_integrand {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (n : ℕ) (x : Plane) :
    Integrable (fun y : Plane => mollifier n y * μ (x - y)) volume :=
  (hasCompactSupport_mollifier n).convolutionExists_left (lsmul ℝ ℝ)
    (contDiff_mollifier n).continuous (memLp_one_iff_integrable.mp hμ).locallyIntegrable x

theorem integrable_product {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (n : ℕ) :
    Integrable (fun q : Plane × Plane => mollifier n q.2 * μ (q.1 - q.2))
      (volume.prod volume) :=
  (integrable_mollifier n).convolution_integrand (lsmul ℝ ℝ) (memLp_one_iff_integrable.mp hμ)

theorem contDiff_density {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (density μ n) :=
  (hasCompactSupport_mollifier n).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_mollifier n) (memLp_one_iff_integrable.mp hμ).locallyIntegrable

theorem memLp_one_density {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (n : ℕ) :
    MemLp (density μ n) 1 volume :=
  memLp_one_iff_integrable.mpr ((integrable_mollifier n).integrable_convolution
    (lsmul ℝ ℝ) (memLp_one_iff_integrable.mp hμ))

/-- Genuine absolute product integrability underlies the mass Fubini. -/
theorem integral_density {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (n : ℕ) :
    (∫ x : Plane, density μ n x) = ∫ x : Plane, μ x := by
  change (∫ x : Plane, (mollifier n ⋆[lsmul ℝ ℝ, volume] μ) x) = _
  rw [integral_convolution (lsmul ℝ ℝ) (integrable_mollifier n)
    (memLp_one_iff_integrable.mp hμ), integral_mollifier]
  simp

/-- AE bounds on the original representative yield EVERY-point bounds on
its actual probability convolution, with exactly the same height. -/
theorem nonneg_le {μ : Plane → ℝ} {M : ℝ} (hμ : MemLp μ 1 volume)
    (hb : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x ∧ μ x ≤ M) (n : ℕ) (x : Plane) :
    0 ≤ density μ n x ∧ density μ n x ≤ M := by
  have ht := (volume : Measure Plane).measurePreserving_sub_left x
  have hbt : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ (x - y) ∧ μ (x - y) ≤ M :=
    ht.quasiMeasurePreserving.ae hb
  have hi := integrable_integrand hμ n x
  change 0 ≤ (∫ y : Plane, mollifier n y * μ (x - y)) ∧ _
  constructor
  · exact integral_nonneg_of_ae (hbt.mono fun y hy => mul_nonneg (mollifier_nonneg n y) hy.1)
  · calc
      _ ≤ ∫ y : Plane, mollifier n y * M :=
        integral_mono_ae hi ((integrable_mollifier n).mul_const M)
          (hbt.mono fun y hy => mul_le_mul_of_nonneg_left hy.2 (mollifier_nonneg n y))
      _ = M := by rw [integral_mul_const, integral_mollifier, one_mul]

/-- AE compact support is used through an actual reflected translation;
no pointwise replacement of the datum is made. -/
theorem zero_of_norm_ge {μ : Plane → ℝ} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (n : ℕ) (x : Plane) (hx : max R 0 + 1 ≤ ‖x‖) : density μ n x = 0 := by
  have ht := (volume : Measure Plane).measurePreserving_sub_left x
  have hst : ∀ᵐ y ∂(volume : Measure Plane),
      x - y ∉ Metric.closedBall (0 : Plane) R → μ (x - y) = 0 :=
    ht.quasiMeasurePreserving.ae hs
  change (∫ y : Plane, mollifier n y * μ (x - y)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [hst] with y hy
  by_cases hk : mollifier n y = 0
  · simp only [hk, zero_mul, Pi.zero_apply]
  · have hys : y ∈ Function.support (mollifier n) := hk
    rw [support_mollifier, Metric.mem_ball, dist_zero_right] at hys
    have hnorm : R < ‖x - y‖ := by
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      have hr := radius_le_one n
      have hmax : R ≤ max R 0 := le_max_left _ _
      linarith
    simp only [hy (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnorm),
      mul_zero, Pi.zero_apply]

theorem tsupport_density_subset {μ : Plane → ℝ} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (n : ℕ) : tsupport (density μ n) ⊆ Metric.ball (0 : Plane) (max R 0 + 2) := by
  have hsub : Function.support (density μ n) ⊆ Metric.closedBall (0 : Plane) (max R 0 + 1) := by
    intro x hx
    by_contra hn
    have hnorm : max R 0 + 1 < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    exact hx (zero_of_norm_ge hs n x hnorm.le)
  have hclosed : tsupport (density μ n) ⊆ Metric.closedBall (0 : Plane) (max R 0 + 1) :=
    closure_minimal hsub Metric.isClosed_closedBall
  intro x hx
  have hn := Metric.mem_closedBall.mp (hclosed hx)
  exact Metric.mem_ball.mpr (by linarith)

theorem hasCompactSupport_density {μ : Plane → ℝ} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (n : ℕ) : HasCompactSupport (density μ n) :=
  (isCompact_closedBall (0 : Plane) (max R 0 + 2)).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_density_subset hs n).trans Metric.ball_subset_closedBall)

theorem exists_lipschitz_density {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (n : ℕ) : ∃ C : NNReal, LipschitzWith C (density μ n) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_density hs n)
    (contDiff_density hμ n) (by simp)

/-- The actual bounded ratio of bump radii permits the primary AE
Lebesgue-differentiation convolution theorem. -/
theorem ae_tendsto_density {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) :
    ∀ᵐ x ∂(volume : Measure Plane), Tendsto (fun n => density μ n x) atTop (𝓝 (μ x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) radius_tendsto_zero (K := 2) _ (memLp_one_iff_integrable.mp hμ).locallyIntegrable
  exact Eventually.of_forall fun n => by dsimp only [bump]; linarith

/-- The common compact support and preserved height yield a genuine L1
majorant, giving actual L1 convergence of the original representatives. -/
theorem tendsto_eLpNorm_sub_one {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) {R M : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hb : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x ∧ μ x ≤ M) :
    Tendsto (fun n => (eLpNorm (fun x => density μ n x - μ x) 1 volume).toReal) atTop (𝓝 0) := by
  let K := Metric.closedBall (0 : Plane) (max R 0 + 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hmajorant : Integrable (fun x : Plane => K.indicator (fun _ => M) x + ‖μ x‖) volume :=
    (((continuous_const : Continuous (fun _ : Plane => M)).continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet).add
      (memLp_one_iff_integrable.mp hμ).norm
  have hbound (n : ℕ) (x : Plane) :
      ‖density μ n x - μ x‖ ≤ K.indicator (fun _ => M) x + ‖μ x‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add _ le_rfl
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (nonneg_le hμ hb n x).1]
      exact (nonneg_le hμ hb n x).2
    · have hnorm : max R 0 + 2 < ‖x‖ := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      rw [indicator_of_notMem hx, zero_of_norm_ge hs n x (by linarith), norm_zero]
  have hlim : ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n => ‖density μ n x - μ x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_tendsto_density hμ] with x hx
    simpa only [sub_self, norm_zero] using (hx.sub_const (μ x)).norm
  have hDCT : Tendsto (fun n => ∫ x : Plane, ‖density μ n x - μ x‖)
      atTop (𝓝 (∫ _x : Plane, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => K.indicator (fun _ => M) x + ‖μ x‖)
      (fun n => ((memLp_one_iff_integrable.mp (memLp_one_density hμ n)).sub
        (memLp_one_iff_integrable.mp hμ)).norm.aestronglyMeasurable) hmajorant
    · intro n
      exact Eventually.of_forall fun x => by simpa only [norm_norm, Pi.sub_apply] using hbound n x
    · exact hlim
  have hnormEq (n : ℕ) : (∫ x : Plane, ‖density μ n x - μ x‖) =
      (eLpNorm (fun x => density μ n x - μ x) 1 volume).toReal := by
    simpa only [Pi.sub_def] using
      integral_norm_vorticity_eq_eLpNorm_one_toReal ((memLp_one_density hμ n).sub hμ)
  simpa only [hnormEq, integral_zero] using hDCT

/-- One actual approximation family, with one common support ball before
all indices, preserves the exact height and mass and converges in L1. -/
theorem approximation {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) {R M : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hb : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x ∧ μ x ≤ M) :
    (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (density μ n) ∧ HasCompactSupport (density μ n) ∧
      tsupport (density μ n) ⊆ Metric.ball (0 : Plane) (max R 0 + 2) ∧
      (∃ C : NNReal, LipschitzWith C (density μ n)) ∧ MemLp (density μ n) 1 volume ∧
      (∀ x, 0 ≤ density μ n x ∧ density μ n x ≤ M) ∧
      (∫ x : Plane, density μ n x) = ∫ x : Plane, μ x) ∧
    Tendsto (fun n => (eLpNorm (fun x => density μ n x - μ x) 1 volume).toReal) atTop (𝓝 0) :=
  ⟨fun n => ⟨contDiff_density hμ n, hasCompactSupport_density hs n,
    tsupport_density_subset hs n, exists_lipschitz_density hμ hs n, memLp_one_density hμ n,
    nonneg_le hμ hb n, integral_density hμ n⟩, tendsto_eLpNorm_sub_one hμ hs hb⟩

end EulerLean.Patch.DensityMollification
