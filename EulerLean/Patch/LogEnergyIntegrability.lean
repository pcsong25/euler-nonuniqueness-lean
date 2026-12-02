import EulerLean.Euler.KernelRadialBounds
import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrability of the actual logarithmic interaction energy

Source: Section 7.1, PDF pp.75–76, in particular the self-energy sign in
(7.2). The logarithmic kernel is `log ‖x-y‖`, with no `1/(2π)` factor.
Its near-pole integrability is proved before any double integral is
interpreted. Compact essential support controls the far logarithm.
No finite-energy, rearrangement, or energy-identity hypothesis is used.
-/

noncomputable section

namespace EulerLean.Patch.LogEnergyIntegrability

open Set Filter MeasureTheory Measure
open scoped ENNReal Topology Interval

def logKernel (z : Plane) : ℝ := Real.log ‖z‖

def nearLog (z : Plane) : ℝ := (Metric.ball (0 : Plane) 1).indicator (fun z => |logKernel z|) z

theorem measurable_logKernel : Measurable logKernel := Real.measurable_log.comp measurable_norm

theorem measurable_nearLog : Measurable nearLog := by
  convert! measurable_logKernel.norm.indicator Metric.isOpen_ball.measurableSet using 1

theorem nearLog_nonneg (z : Plane) : 0 ≤ nearLog z := indicator_nonneg (fun _ _ => abs_nonneg _) _

/-- The locally integrable physical kernel dominates the absolute log
near zero; the value assigned at the single pole does not imply finiteness. -/
theorem integrable_logKernel_ball_one :
    IntegrableOn logKernel (Metric.ball (0 : Plane) 1) volume := by
  apply (integrableOn_kernel_ball 1).norm.mono' measurable_logKernel.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  rw [Real.norm_eq_abs, logKernel, abs_of_nonpos (Real.log_nonpos (norm_nonneg z) hz1.le), norm_kernel]
  exact neg_le.mpr (Real.neg_inv_le_log (norm_nonneg z))

theorem integrable_nearLog : Integrable nearLog volume := by
  have hi : IntegrableOn (fun z => |logKernel z|) (Metric.ball (0 : Plane) 1) volume :=
    integrable_logKernel_ball_one.abs
  exact hi.integrable_indicator Metric.isOpen_ball.measurableSet

/-- The scalar radial integral is evaluated by an actual improper FTC.
Its integrability follows independently from local integrability of log. -/
theorem integral_radius_mul_neg_log :
    (∫ r : ℝ in (0 : ℝ)..1, -(r * Real.log r)) = 1 / 4 := by
  let F : ℝ → ℝ := fun r => -(r ^ 2 * Real.log r) / 2 + r ^ 2 / 4
  have hint : IntervalIntegrable (fun r : ℝ => -(r * Real.log r)) volume 0 1 := by
    convert! (intervalIntegral.intervalIntegrable_log'.mul_continuousOn
      continuous_id.continuousOn).neg using 1
    funext r
    simp only [Pi.neg_apply, id_eq, mul_comm]
  have ha : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 2)
    have he : (fun r : ℝ => Real.log r * r ^ (2 : ℝ)) = fun r => r ^ 2 * Real.log r := by
      funext r
      rw [Real.rpow_two]
      ring
    rw [he] at ht
    have hp : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)))
    simpa only [F, neg_zero, zero_div, add_zero] using (ht.neg.div_const 2).add (hp.div_const 4)
  have hb : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (1 / 4)) := by
    have hc : ContinuousAt F 1 := by dsimp [F]; fun_prop (disch := norm_num)
    simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (-(r * Real.log r)) r := by
    have h := ((((hasDerivAt_pow 2 r).mul (Real.hasDerivAt_log hr.1.ne')).neg.div_const 2).add
      ((hasDerivAt_pow 2 r).div_const 4))
    convert! h using 1
    dsimp [F]
    field_simp
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (0 : ℝ) < 1) hd hint ha hb

/-- Absolute integrability was established before this exact polar
calculation of the planar logarithmic pole. -/
theorem integral_nearLog : (∫ z : Plane, nearLog z) = Real.pi / 2 := by
  let f : ℝ → ℝ := (Iio (1 : ℝ)).indicator (fun r => |Real.log r|)
  have hf : Measurable f := Real.measurable_log.norm.indicator measurableSet_Iio
  have heq : (fun z : Plane => f ‖z‖) = nearLog := by
    funext z
    by_cases hz : ‖z‖ < 1
    · simp only [f, nearLog, logKernel, indicator_of_mem (show ‖z‖ ∈ Iio (1 : ℝ) from hz),
        indicator_of_mem (show z ∈ Metric.ball (0 : Plane) 1 from by
          simpa only [Metric.mem_ball, dist_zero_right] using hz)]
    · simp only [f, nearLog, indicator_of_notMem (show ‖z‖ ∉ Iio (1 : ℝ) from hz),
        indicator_of_notMem (show z ∉ Metric.ball (0 : Plane) 1 from by
          simpa only [Metric.mem_ball, dist_zero_right] using hz)]
  have hrad := Euler.integral_radial_complex hf (heq.symm ▸ integrable_nearLog)
  rw [heq] at hrad
  rw [hrad]
  have hradial : (fun r : ℝ => r * f r) =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) 1).indicator (fun r => -(r * Real.log r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases h1 : r < 1
    · simp only [f, indicator_of_mem (show r ∈ Iio (1 : ℝ) from h1),
        indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr, h1⟩),
        abs_of_nonpos (Real.log_nonpos hr.le h1.le)]
      ring
    · simp only [f, indicator_of_notMem (show r ∉ Iio (1 : ℝ) from h1), mul_zero,
        indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h => h1 h.2)]
  rw [integral_congr_ae hradial, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_radius_mul_neg_log]
  ring

/-- Every translation/reflection has the same genuine near-pole integral. -/
theorem integrable_nearLog_sub_left (x : Plane) :
    Integrable (fun y : Plane => nearLog (x - y)) volume ∧
      (∫ y : Plane, nearLog (x - y)) = Real.pi / 2 := by
  have hm := (volume : Measure Plane).measurePreserving_sub_left x
  refine ⟨hm.integrable_comp_of_integrable integrable_nearLog, ?_⟩
  exact (hm.integral_comp (Homeomorph.subLeft x).measurableEmbedding nearLog).trans integral_nearLog

/-- Genuine product integrability of the L1-weighted translated pole;
the inner integral of its norm is computed before reverse Fubini. -/
theorem integrable_weighted_nearLog {μ : Plane → ℝ} (hμ : Integrable μ volume) :
    Integrable (fun q : Plane × Plane => |μ q.1| * nearLog (q.1 - q.2)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable
      (fun q : Plane × Plane => |μ q.1| * nearLog (q.1 - q.2)) (volume.prod volume) := by
    convert! hμ.norm.aestronglyMeasurable.comp_fst.mul
      (measurable_nearLog.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable using 1
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (fun x => (integrable_nearLog_sub_left x).1.const_mul |μ x|), ?_⟩
  have heq (x : Plane) : (∫ y : Plane, ‖|μ x| * nearLog (x - y)‖) = |μ x| * (Real.pi / 2) := by
    simp_rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (nearLog_nonneg _)]
    rw [integral_const_mul, (integrable_nearLog_sub_left x).2]
  simpa only [heq] using hμ.abs.mul_const (Real.pi / 2)

def farConstant (R : ℝ) : ℝ := Real.log (max 1 (2 * R))

theorem farConstant_nonneg (R : ℝ) : 0 ≤ farConstant R :=
  Real.log_nonneg (le_max_left _ _)

/-- Compact support bounds only the far part. The actual near singularity
is retained as the separately proved integrable function `nearLog`. -/
theorem abs_logKernel_sub_le {R : ℝ} {x y : Plane}
    (hx : x ∈ Metric.closedBall (0 : Plane) R) (hy : y ∈ Metric.closedBall (0 : Plane) R) :
    |logKernel (x - y)| ≤ nearLog (x - y) + farConstant R := by
  by_cases hnear : ‖x - y‖ < 1
  · rw [nearLog, indicator_of_mem (show x - y ∈ Metric.ball (0 : Plane) 1 from by
      simpa only [Metric.mem_ball, dist_zero_right] using hnear)]
    exact le_add_of_nonneg_right (farConstant_nonneg R)
  · have hnorm : 1 ≤ ‖x - y‖ := le_of_not_gt hnear
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hyR : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    have hsize : ‖x - y‖ ≤ max 1 (2 * R) :=
      ((norm_sub_le x y).trans (by linarith)).trans (le_max_right _ _)
    rw [nearLog, indicator_of_notMem (show x - y ∉ Metric.ball (0 : Plane) 1 from by
      simpa only [Metric.mem_ball, dist_zero_right] using hnear), zero_add, logKernel,
      abs_of_nonneg (Real.log_nonneg hnorm)]
    exact Real.log_le_log (by linarith) hsize

/-- Essential support and the actual finite L-infinity norm give an
integrable near/far majorant on the product; signs of μ are unrestricted. -/
theorem ae_norm_log_interaction_le {μ : Plane → ℝ}
    (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    ∀ᵐ q : Plane × Plane ∂(volume.prod volume),
      ‖logKernel (q.1 - q.2) * μ q.1 * μ q.2‖ ≤
        (eLpNorm μ ⊤ volume).toReal * (|μ q.1| * nearLog (q.1 - q.2)) +
          farConstant R * (|μ q.1| * |μ q.2|) := by
  let B := (eLpNorm μ ⊤ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hxs := (quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hsupport
  have hys := (quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hsupport
  have hyB := (quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae (Euler.norm_ae_le_eLpNorm_top_toReal hTop)
  filter_upwards [hxs, hys, hyB] with q hqx hqy hqB
  change ‖logKernel (q.1 - q.2) * μ q.1 * μ q.2‖ ≤
    B * (|μ q.1| * nearLog (q.1 - q.2)) + farConstant R * (|μ q.1| * |μ q.2|)
  by_cases hx0 : μ q.1 = 0
  · simp only [hx0, mul_zero, zero_mul, norm_zero, abs_zero, zero_add, le_refl]
  by_cases hy0 : μ q.2 = 0
  · simp only [hy0, mul_zero, norm_zero, abs_zero, add_zero]
    exact mul_nonneg hB (mul_nonneg (abs_nonneg _) (nearLog_nonneg _))
  have hx : q.1 ∈ Metric.closedBall (0 : Plane) R := by
    by_contra hn
    exact hx0 (hqx hn)
  have hy : q.2 ∈ Metric.closedBall (0 : Plane) R := by
    by_contra hn
    exact hy0 (hqy hn)
  have hlog := abs_logKernel_sub_le hx hy
  have htop : |μ q.2| ≤ B := by simpa only [Real.norm_eq_abs] using hqB
  simp only [norm_mul, Real.norm_eq_abs]
  calc
    _ ≤ (nearLog (q.1 - q.2) + farConstant R) * |μ q.1| * |μ q.2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (abs_nonneg _)) (abs_nonneg _)
    _ = (|μ q.1| * nearLog (q.1 - q.2)) * |μ q.2| +
        farConstant R * (|μ q.1| * |μ q.2|) := by ring
    _ ≤ (|μ q.1| * nearLog (q.1 - q.2)) * B +
        farConstant R * (|μ q.1| * |μ q.2|) :=
      add_le_add (mul_le_mul_of_nonneg_left htop
        (mul_nonneg (abs_nonneg _) (nearLog_nonneg _))) le_rfl
    _ = _ := by ring

/-- Genuine absolute double integrability is proved before Fubini or any
real-valued energy identity is used. No nonnegativity hypothesis is needed. -/
theorem integrable_log_interaction {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    Integrable (fun q : Plane × Plane => logKernel (q.1 - q.2) * μ q.1 * μ q.2)
      (volume.prod volume) := by
  have hμ : Integrable μ volume := memLp_one_iff_integrable.mp h1
  have hnear := (integrable_weighted_nearLog hμ).const_mul (eLpNorm μ ⊤ volume).toReal
  have hfar := (hμ.abs.mul_prod hμ.abs).const_mul (farConstant R)
  have hm : AEStronglyMeasurable
      (fun q : Plane × Plane => logKernel (q.1 - q.2) * μ q.1 * μ q.2) (volume.prod volume) :=
    ((measurable_logKernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hμ.aestronglyMeasurable.comp_fst).mul hμ.aestronglyMeasurable.comp_snd
  exact (hnear.add hfar).mono' hm (ae_norm_log_interaction_le hTop hsupport)

/-- An explicit finite bound in terms of the genuine L1 and L-infinity
norms and essential support radius. All three product integrals are
certified integrable before their values are compared. -/
theorem integral_norm_log_interaction_le {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    (∫ q : Plane × Plane, ‖logKernel (q.1 - q.2) * μ q.1 * μ q.2‖ ∂(volume.prod volume)) ≤
      (Real.pi / 2) * (eLpNorm μ ⊤ volume).toReal * (eLpNorm μ 1 volume).toReal +
        farConstant R * (eLpNorm μ 1 volume).toReal ^ 2 := by
  have hμ : Integrable μ volume := memLp_one_iff_integrable.mp h1
  have hn := integrable_weighted_nearLog hμ
  have hf := hμ.abs.mul_prod hμ.abs
  have hi := integrable_log_interaction h1 hTop hsupport
  have hmass : (∫ x : Plane, |μ x|) = (eLpNorm μ 1 volume).toReal := by
    simpa only [Real.norm_eq_abs] using Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal h1
  have hnear : (∫ q : Plane × Plane, |μ q.1| * nearLog (q.1 - q.2) ∂(volume.prod volume)) =
      (eLpNorm μ 1 volume).toReal * (Real.pi / 2) := by
    rw [integral_prod _ hn]
    simp_rw [integral_const_mul, (integrable_nearLog_sub_left _).2]
    rw [integral_mul_const, hmass]
  have hfar : (∫ q : Plane × Plane, |μ q.1| * |μ q.2| ∂(volume.prod volume)) =
      (eLpNorm μ 1 volume).toReal ^ 2 := by
    rw [integral_prod_mul (fun x : Plane => |μ x|) (fun x : Plane => |μ x|), hmass, pow_two]
  have hb := integral_mono_ae hi.norm
    ((hn.const_mul (eLpNorm μ ⊤ volume).toReal).add (hf.const_mul (farConstant R)))
    (ae_norm_log_interaction_le hTop hsupport)
  simp only [Pi.add_apply] at hb
  rw [integral_add (hn.const_mul _) (hf.const_mul _), integral_const_mul,
    integral_const_mul, hnear, hfar] at hb
  exact hb.trans_eq (by ring)

/-- The source's self-energy has its actual minus sign and normalization. -/
def selfEnergy (μ : Plane → ℝ) : ℝ :=
  -(∫ q : Plane × Plane, logKernel (q.1 - q.2) * μ q.1 * μ q.2 ∂(volume.prod volume))

/-- The literal iterated energy is justified by the proved absolute
double integrability, rather than a convention for a divergent integral. -/
theorem selfEnergy_eq_neg_iterated {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    selfEnergy μ = -(∫ x : Plane, ∫ y : Plane, Real.log ‖x - y‖ * μ x * μ y) := by
  rw [selfEnergy, integral_prod _ (integrable_log_interaction h1 hTop hsupport)]
  rfl

end EulerLean.Patch.LogEnergyIntegrability
