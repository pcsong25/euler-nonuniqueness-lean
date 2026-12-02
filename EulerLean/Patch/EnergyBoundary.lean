import EulerLean.Patch.NeutralLogPotentialDecay
import EulerLean.Euler.NeutralCanonicalL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Actual neutral energy boundary estimates

The source integration by parts on page 76 requires a boundary term at
infinity to vanish. Both the potential and velocity here are the literal
canonical integrals. Their previously proved neutral decays give a genuine
integrable bound for a compact annular cutoff derivative. No energy identity
or boundary limit is assumed.
-/

noncomputable section

namespace EulerLean.Patch.EnergyBoundary

open Set Filter MeasureTheory Euler LogPotentialGradient
open scoped ENNReal Topology

theorem memLp_of_ae_compact_support {ω : Plane → ℝ} (hTop : MemLp ω ⊤ volume)
    {R : ℝ} (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ω x = 0) (p : ℝ≥0∞) : MemLp ω p volume := by
  let K := Metric.closedBall (0 : Plane) R
  have hi : MemLp (K.indicator ω) p volume := by
    apply (hTop.indicator measurableSet_closedBall).mono_exponent_of_measure_support_ne_top
      (s := K) (fun x hx => indicator_of_notMem hx ω) measure_closedBall_lt_top.ne le_top
  apply MemLp.ae_eq (hf_Lp := hi)
  filter_upwards [hs] with x hx
  by_cases h : x ∈ K
  · exact indicator_of_mem h ω
  · rw [indicator_of_notMem h ω, hx h]

def boundary (ω : Plane → ℝ) (χ : Plane → ℝ) (x : Plane) : ℝ :=
  potential ω x * inner ℝ (canonicalVelocity ω x) (perp (gradient χ x))

theorem abs_boundary_le {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R S C : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    (hz : (∫ x : Plane, ω x) = 0) (hS : 0 < S) (hRS : 2 * max R 0 ≤ S)
    {χ : Plane → ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ x, ‖gradient χ x‖ ≤ C / S)
    (hin : ∀ x, ‖x‖ < S → gradient χ x = 0)
    (hout : ∀ x, 2 * S < ‖x‖ → gradient χ x = 0) (x : Plane) :
    |boundary ω χ x| ≤ (Metric.closedBall (0 : Plane) (2 * S)).indicator
      (fun _ => C * (2 * max R 0 * (eLpNorm ω 1 volume).toReal) ^ 2 / S ^ 4) x := by
  let D := 2 * max R 0 * (eLpNorm ω 1 volume).toReal
  have hD : 0 ≤ D := by dsimp [D]; positivity
  by_cases hxout : x ∈ Metric.closedBall (0 : Plane) (2 * S)
  · rw [indicator_of_mem hxout]
    by_cases hxin : ‖x‖ < S
    · simp only [boundary, hin x hxin, perp_zero, inner_zero_right, mul_zero, abs_zero]
      positivity
    have hxS : S ≤ ‖x‖ := le_of_not_gt hxin
    have hxp : 0 < ‖x‖ := hS.trans_le hxS
    have hp : |potential ω x| ≤ D / S :=
      (NeutralLogPotentialDecay.abs_potential_le_far_max h1 hTop hs hz hxp (hRS.trans hxS)).trans
        (div_le_div_of_nonneg_left hD hS hxS)
    have hs' : ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (0 : Plane) (max R 0) → ω y = 0 := by
      filter_upwards [hs] with y hy
      exact fun hn => hy (fun h => hn (Metric.closedBall_subset_closedBall (le_max_left _ _) h))
    have hu : ‖canonicalVelocity ω x‖ ≤ D / S ^ 2 :=
      (NeutralCanonicalL2.norm_canonicalVelocity_le_far (by norm_num : (2 : ℝ) < 3) h1
        (memLp_of_ae_compact_support hTop hs _) hz hs' hxp (hRS.trans hxS)).trans
          (div_le_div_of_nonneg_left hD (sq_pos_of_pos hS) (pow_le_pow_left₀ hS.le hxS 2))
    calc
      _ ≤ |potential ω x| * (‖canonicalVelocity ω x‖ * ‖gradient χ x‖) := by
        rw [boundary, abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [norm_perp] using
          (abs_real_inner_le_norm (canonicalVelocity ω x) (perp (gradient χ x)))) (abs_nonneg _)
      _ ≤ (D / S) * ((D / S ^ 2) * (C / S)) :=
        mul_le_mul hp (mul_le_mul hu (hgrad x) (norm_nonneg _) (div_nonneg hD (sq_nonneg _)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (div_nonneg hD hS.le)
      _ = _ := by dsimp only [D]; field_simp
  · have hout' : 2 * S < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hxout
    simp only [indicator_of_notMem hxout, boundary, hout x hout', perp_zero, inner_zero_right,
      mul_zero, abs_zero, le_refl]

theorem integral_boundary_bound {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R S C : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    (hz : (∫ x : Plane, ω x) = 0) (hS : 0 < S) (hRS : 2 * max R 0 ≤ S)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ 1 χ) (hC : 0 ≤ C)
    (hgrad : ∀ x, ‖gradient χ x‖ ≤ C / S)
    (hin : ∀ x, ‖x‖ < S → gradient χ x = 0)
    (hout : ∀ x, 2 * S < ‖x‖ → gradient χ x = 0) :
    Integrable (boundary ω χ) volume ∧
      |∫ x : Plane, boundary ω χ x| ≤
        4 * Real.pi * C * (2 * max R 0 * (eLpNorm ω 1 volume).toReal) ^ 2 / S ^ 2 := by
  let D := 2 * max R 0 * (eLpNorm ω 1 volume).toReal
  let M := C * D ^ 2 / S ^ 4
  let K := Metric.closedBall (0 : Plane) (2 * S)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hg : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hχ.continuous_fderiv (by norm_num))
  have hb : Continuous (boundary ω χ) :=
    (contDiff_one_potential h1 hTop hs).continuous.mul
      ((continuous_canonicalVelocity_of_memLp_one_top h1 hTop).inner (continuous_const.mul hg))
  have hi : Integrable (K.indicator (fun _ => M)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hbound (x : Plane) : ‖boundary ω χ x‖ ≤ K.indicator (fun _ => M) x := by
    simpa only [Real.norm_eq_abs] using abs_boundary_le h1 hTop hs hz hS hRS hC hgrad hin hout x
  refine ⟨hi.mono' hb.aestronglyMeasurable (Eventually.of_forall hbound), ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x : Plane, K.indicator (fun _ => M) x :=
      norm_integral_le_of_norm_le hi (Eventually.of_forall hbound)
    _ = _ := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real,
        Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * S)]
      simp only [ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
      dsimp [M, D]
      field_simp
      ring

end EulerLean.Patch.EnergyBoundary
