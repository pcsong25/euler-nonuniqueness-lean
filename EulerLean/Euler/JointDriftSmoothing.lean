import EulerLean.Euler.MollifierApproximation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! First joint approximation piece for generic source Lemma6.4, PDF65–66.
The actual drift is zero-extended from the physical unit slab, then convolved
with explicit positive normalized compact kernels on R x Plane. This gives
joint smoothness and the original speed bound without continuity of u.
Spatial divergence, gradient estimates, convergence and flow existence are
separate obligations and are not asserted by this first piece. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointDriftSmoothing
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology Convolution

abbrev Spacetime := ℝ × Plane

def slab : Set Spacetime := Icc (0 : ℝ) 1 ×ˢ univ

def zeroExtend (u : ℝ → Plane → Plane) : Spacetime → Plane :=
  slab.indicator (Function.uncurry u)

private def bump (n : ℕ) : ContDiffBump (0 : Spacetime) where
  rIn := MollifierApproximation.radius n / 2
  rOut := MollifierApproximation.radius n
  rIn_pos := half_pos (MollifierApproximation.radius_pos n)
  rIn_lt_rOut := half_lt_self (MollifierApproximation.radius_pos n)

def kernel (n : ℕ) : Spacetime → ℝ := (bump n).normed volume

def smoothed (u : ℝ → Plane → Plane) (n : ℕ) : Spacetime → Plane :=
  kernel n ⋆[lsmul ℝ ℝ, volume] zeroExtend u

theorem zeroExtend_data {u : ℝ → Plane → Plane} {U : ℝ} (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U) :
    MemLp (zeroExtend u) ⊤ volume ∧ ∀ᵐ z ∂(volume : Measure Spacetime), ‖zeroExtend u z‖ ≤ U := by
  have hs : MeasurableSet slab := measurableSet_Icc.prod MeasurableSet.univ
  have hm : (volume : Measure Spacetime).restrict slab =
      ((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane) := by
    exact (Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Plane)) (Icc (0 : ℝ) 1)).symm
  have hum : AEStronglyMeasurable (zeroExtend u) (volume : Measure Spacetime) := by
    apply (aestronglyMeasurable_indicator_iff hs).mpr
    simpa only [hm] using hu
  have hb : ∀ᵐ z ∂(volume : Measure Spacetime), z ∈ slab → ‖u z.1 z.2‖ ≤ U := by
    apply (ae_restrict_iff' hs).mp
    simpa only [hm] using hspeed
  have hbound : ∀ᵐ z ∂(volume : Measure Spacetime), ‖zeroExtend u z‖ ≤ U := by
    filter_upwards [hb] with z hz
    by_cases hzs : z ∈ slab
    · rw [zeroExtend, indicator_of_mem hzs]
      change ‖u z.1 z.2‖ ≤ U
      exact hz hzs
    · simpa only [zeroExtend, indicator_of_notMem hzs, norm_zero] using hU
  exact ⟨memLp_top_of_bound hum U hbound, hbound⟩

theorem joint_smoothing {u : ℝ → Plane → Plane} {U : ℝ} (hU : 0 ≤ U)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U) :
    MemLp (zeroExtend u) ⊤ volume ∧
    (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (kernel n) ∧ HasCompactSupport (kernel n) ∧
      (∀ z, 0 ≤ kernel n z) ∧ Integrable (kernel n) volume ∧
      (∫ z : Spacetime, kernel n z) = 1 ∧
      tsupport (kernel n) = Metric.closedBall (0 : Spacetime) (MollifierApproximation.radius n) ∧
      ContDiff ℝ (⊤ : ℕ∞) (smoothed u n) ∧
      ∀ z : Spacetime, Integrable (fun y => kernel n y • zeroExtend u (z - y)) volume ∧
        ‖smoothed u n z‖ ≤ U) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, tsupport (kernel n) ⊆ Metric.ball 0 ε := by
  obtain ⟨hext, hbound⟩ := zeroExtend_data hU hu hspeed
  have hKernel (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (kernel n) ∧ HasCompactSupport (kernel n) ∧
      (∀ z, 0 ≤ kernel n z) ∧ Integrable (kernel n) volume ∧
      (∫ z : Spacetime, kernel n z) = 1 ∧
      tsupport (kernel n) = Metric.closedBall (0 : Spacetime) (MollifierApproximation.radius n) :=
    ⟨(bump n).contDiff_normed, (bump n).hasCompactSupport_normed,
      (bump n).nonneg_normed, (bump n).integrable_normed,
      (bump n).integral_normed, (bump n).tsupport_normed_eq⟩
  refine ⟨hext, ?_, ?_⟩
  · intro n
    obtain ⟨hC, hc, hpos, hI, hOne, hSupport⟩ := hKernel n
    have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothed u n) :=
      hc.contDiff_convolution_left (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (lsmul ℝ ℝ) hC (hext.locallyIntegrable le_top)
    refine ⟨hC, hc, hpos, hI, hOne, hSupport, hSmooth, ?_⟩
    intro z
    have hIntegral : Integrable (fun y => kernel n y • zeroExtend u (z - y)) volume :=
      hc.convolutionExists_left (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (lsmul ℝ ℝ) hC.continuous (hext.locallyIntegrable le_top) z
    refine ⟨hIntegral, ?_⟩
    have hb := (((volume : Measure ℝ).prod (volume : Measure Plane)).measurePreserving_sub_left z).quasiMeasurePreserving.ae hbound
    change ‖∫ y : Spacetime, kernel n y • zeroExtend u (z - y)‖ ≤ U
    calc
      _ ≤ ∫ y : Spacetime, kernel n y * U := by
        apply norm_integral_le_of_norm_le (hI.mul_const U)
        filter_upwards [hb] with y hy
        rw [norm_smul, Real.norm_of_nonneg (hpos y)]
        exact mul_le_mul_of_nonneg_left hy (hpos y)
      _ = U := by rw [integral_mul_const, hOne, one_mul]
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (MollifierApproximation.radius_tendsto_zero.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn z hz => ?_⟩
    rw [(hKernel n).2.2.2.2.2, Metric.mem_closedBall] at hz
    exact Metric.mem_ball.mpr (hz.trans_lt (hN n hn))

end EulerLean.Euler.JointDriftSmoothing
