import EulerLean.Euler.CanonicalVelocity
import Mathlib.Analysis.Convolution

/-!
Absolute convergence of the actual canonical row almost everywhere follows
from L1 alone. The near kernel is genuinely integrable; the far kernel is
bounded by one. This does not assert convergence at every spatial point.
The normalization remains the paper's K(x)=x-perp/|x|^2 (PDF3).
-/

noncomputable section
namespace EulerLean.Euler.CanonicalAEIntegrability
open MeasureTheory Set Filter
open scoped ENNReal

theorem integrable_rows {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y : Plane => ω y • kernel (x-y)) volume := by
  let near : Plane → Plane := (Metric.ball (0:Plane) 1).indicator kernel
  let far : Plane → Plane := (Metric.ball (0:Plane) 1)ᶜ.indicator kernel
  have hω : Integrable ω volume := memLp_one_iff_integrable.mp h1
  have hnear : Integrable near volume :=
    (integrableOn_kernel_ball 1).integrable_indicator Metric.isOpen_ball.measurableSet
  have hfarNorm (z:Plane) : ‖far z‖ ≤ 1 := by
    by_cases hz : z ∈ Metric.ball (0:Plane) 1
    · simp [far, hz]
    · dsimp only [far]
      rw [indicator_of_mem (show z ∈ (Metric.ball (0:Plane) 1)ᶜ from hz)]
      apply norm_kernel_le_one_of_one_le
      exact le_of_not_gt (fun h => hz (by simpa only [Metric.mem_ball, dist_zero_right] using h))
  have hfar (x:Plane) : Integrable (fun y:Plane => ω y • far (x-y)) volume := by
    apply hω.norm.mono'
      (hω.aestronglyMeasurable.smul
        (((measurable_kernel.indicator Metric.isOpen_ball.measurableSet.compl).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable))
    exact Eventually.of_forall fun y => by
      change ‖ω y • far (x-y)‖ ≤ ‖ω y‖
      simpa only [norm_smul, mul_one] using
        mul_le_mul_of_nonneg_left (hfarNorm (x-y)) (norm_nonneg (ω y))
  have hnearAE := hω.ae_convolution_exists
    (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)) hnear
  filter_upwards [hnearAE] with x hx
  exact (hx.integrable.add (hfar x)).congr (Eventually.of_forall fun y => by
    by_cases hz : x-y ∈ Metric.ball (0:Plane) 1 <;>
      simp [ContinuousLinearMap.lsmul_apply, near, far, hz])

theorem canonicalVelocity_sub {ω ν : Plane → ℝ}
    (hω : MemLp ω 1 volume) (hν : MemLp ν 1 volume) :
    canonicalVelocity (ω-ν) =ᵐ[volume]
      fun x => canonicalVelocity ω x-canonicalVelocity ν x := by
  filter_upwards [integrable_rows hω, integrable_rows hν] with x hx hy
  simpa only [canonicalVelocity, Pi.sub_apply, sub_smul] using integral_sub hx hy

end EulerLean.Euler.CanonicalAEIntegrability
