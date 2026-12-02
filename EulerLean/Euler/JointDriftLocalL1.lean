import EulerLean.Euler.JointDriftSmoothing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Auxiliary local spacetime approximation for source Lemma6.4, printed65–66.
The structural bump below is definitionally the SAME frozen111 kernel, not
a second smoothing. Only the original slab measurability/speed are inputs. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointDriftLocalL1
open Set Filter MeasureTheory ContinuousLinearMap JointDriftSmoothing
open scoped ENNReal Topology Convolution

private def kernelView (n : ℕ) : ContDiffBump (0 : Spacetime) where
  rIn := MollifierApproximation.radius n / 2
  rOut := MollifierApproximation.radius n
  rIn_pos := half_pos (MollifierApproximation.radius_pos n)
  rIn_lt_rOut := half_lt_self (MollifierApproximation.radius_pos n)

private theorem kernel_eq (n : ℕ) :
    JointDriftSmoothing.kernel n = (kernelView n).normed volume := rfl

private theorem ae_smoothed_tendsto {u : ℝ → Plane → Plane} {U : ℝ}
    (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U) :
    ∀ᵐ z ∂(volume : Measure Spacetime),
      Tendsto (fun n : ℕ => smoothed u n z) atTop (𝓝 (zeroExtend u z)) := by
  have hData := zeroExtend_data hU hu hspeed
  have hratio : ∀ᶠ n : ℕ in atTop,
      (kernelView n).rOut ≤ 2 * (kernelView n).rIn := by
    filter_upwards with n
    change MollifierApproximation.radius n ≤ 2 * (MollifierApproximation.radius n / 2)
    linarith
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := kernelView) (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
    MollifierApproximation.radius_tendsto_zero hratio (hData.1.locallyIntegrable le_top)
  simpa only [← Measure.volume_eq_prod ℝ Plane, ← kernel_eq, smoothed] using hlim

theorem local_l1_convergence {u : ℝ → Plane → Plane} {U : ℝ}
    (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U) (R : ℝ) :
    (∀ n : ℕ, IntegrableOn
      (fun z : Spacetime => ‖smoothed u n z - u z.1 z.2‖)
      (Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R) volume) ∧
    Tendsto (fun n : ℕ => ∫ z in Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R,
      ‖smoothed u n z - u z.1 z.2‖) atTop (𝓝 0) := by
  let S : Set Spacetime := Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R
  let μ : Measure Spacetime := volume.restrict S
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_ball
  have hSfinite : (volume : Measure Spacetime) S < ∞ := by
    apply lt_of_le_of_lt (measure_mono (show S ⊆
      Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Plane) R from
      fun z hz => ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩))
    exact (isCompact_Icc.prod (isCompact_closedBall (0 : Plane) R)).measure_lt_top
  have hConst : Integrable (fun _ : Spacetime => 2 * U) μ :=
    integrableOn_const hSfinite.ne
  have hData := zeroExtend_data hU hu hspeed
  have hSmooth := JointDriftSmoothing.joint_smoothing hU hu hspeed
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun z : Spacetime => ‖smoothed u n z - zeroExtend u z‖) μ :=
    (((hSmooth.2.1 n).2.2.2.2.2.2.1.continuous.aestronglyMeasurable.sub
      hData.1.aestronglyMeasurable).norm).restrict
  have hb (n : ℕ) : ∀ᵐ z ∂μ,
      ‖‖smoothed u n z - zeroExtend u z‖‖ ≤ 2 * U := by
    filter_upwards [ae_restrict_of_ae hData.2] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ‖smoothed u n z‖ + ‖zeroExtend u z‖ := norm_sub_le _ _
      _ ≤ U + U := add_le_add ((hSmooth.2.1 n).2.2.2.2.2.2.2 z).2 hz
      _ = _ := by ring
  have hI (n : ℕ) : Integrable
      (fun z : Spacetime => ‖smoothed u n z - zeroExtend u z‖) μ :=
    hConst.mono' (hm n) (hb n)
  have he (n : ℕ) : (fun z : Spacetime => ‖smoothed u n z - zeroExtend u z‖) =ᵐ[μ]
      (fun z : Spacetime => ‖smoothed u n z - u z.1 z.2‖) := by
    filter_upwards [ae_restrict_mem hSm] with z hz
    have hzSlab : z ∈ slab := ⟨hz.1, mem_univ _⟩
    rw [zeroExtend, indicator_of_mem hzSlab]
    rfl
  refine ⟨fun n => (hI n).congr (he n), ?_⟩
  have hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n : ℕ => ‖smoothed u n z - zeroExtend u z‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (ae_smoothed_tendsto hU hu hspeed)] with z hz
    simpa only [sub_self, norm_zero] using
      (hz.sub (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => zeroExtend u z) atTop (𝓝 (zeroExtend u z)))).norm
  have hDCT := tendsto_integral_of_dominated_convergence
    (fun _ : Spacetime => 2 * U) hm hConst hb hlim
  have hResult : Tendsto (fun n : ℕ => ∫ z,
      ‖smoothed u n z - zeroExtend u z‖ ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using hDCT
  exact hResult.congr' (Eventually.of_forall fun n => integral_congr_ae (he n))

end EulerLean.Euler.JointDriftLocalL1
