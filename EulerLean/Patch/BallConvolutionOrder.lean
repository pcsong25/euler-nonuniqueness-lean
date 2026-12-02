import EulerLean.Patch.PolarizationRadial
import EulerLean.Patch.DistanceDistribution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Actual radial order of convolution with a ball

The integral is literal, with each translated row integrable from L1.
Pairing the two reflected rows proves radial order; no rearrangement or
radial-convolution theorem is supplied as a premise.
-/

noncomputable section

namespace EulerLean.Patch.BallConvolutionOrder

open Set Filter MeasureTheory Measure Polarization PolarizationRadial
open scoped ENNReal Topology

def weight (r : ℝ) (x z : Plane) : ℝ := if dist x z < r then 1 else 0

def average (μ : Plane → ℝ) (r : ℝ) (x : Plane) : ℝ :=
  ∫ z : Plane, weight r x z * μ z

theorem measurable_weight (r : ℝ) (x : Plane) : Measurable (weight r x) := by
  exact measurable_const.ite ((continuous_const.dist continuous_id).measurable measurableSet_Iio) measurable_const

theorem norm_weight_le (r : ℝ) (x z : Plane) : ‖weight r x z‖ ≤ 1 := by
  unfold weight
  split_ifs <;> norm_num

theorem integrable_row {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (r : ℝ) (x : Plane) :
    Integrable (fun z => weight r x z * μ z) volume := by
  have hi : Integrable (fun z => μ z * weight r x z) volume :=
    (memLp_one_iff_integrable.mp hμ).smul_bdd 1
      (measurable_weight r x).aestronglyMeasurable (Eventually.of_forall (norm_weight_le r x))
  simpa only [mul_comm] using hi

theorem weight_reflection (e : Plane ≃ₗᵢ[ℝ] Plane) (c r : ℝ) (x z : Plane) :
    weight r x (reflection e c z) = weight r (reflection e c x) z := by
  simp only [weight, dist_reflection_left]

theorem integral_reflected_row (e : Plane ≃ₗᵢ[ℝ] Plane) (c r : ℝ) {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (x : Plane) :
    (∫ z : Plane, weight r x z * μ (reflection e c z)) = average μ r (reflection e c x) := by
  have hσ := reflection_measurePreserving e c
  have hi := integrable_row (hμ.comp_measurePreserving hσ) r x
  have hj := integrable_row hμ r (reflection e c x)
  have he := hσ.integral_comp (reflectionHomeomorph e c).measurableEmbedding
    (fun z => weight r x z * μ (reflection e c z))
  simp only [reflection_involutive, weight_reflection] at he
  exact he.symm

theorem average_order_of_reflection {μ : Plane → ℝ} (hμ : MemLp μ 1 volume)
    (horder : ∀ x y : Plane, ‖x‖ ≤ ‖y‖ → μ y ≤ μ x)
    (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) {x : Plane}
    (hx : x ∈ halfPlane e c) : average μ r (reflection e c x) ≤ average μ r x := by
  let σ := reflection e c
  let y := σ x
  have hw (z : Plane) (hz : z ∈ halfPlane e c) : weight r y z ≤ weight r x z := by
    simpa only [weight, ← dist_reflection_left] using ball_weight_le e c r hx hz
  have hg (z : Plane) (hz : z ∈ halfPlane e c) : μ (σ z) ≤ μ z :=
    horder z (σ z) (norm_le_norm_reflection e hc hz)
  have hsign (z : Plane) : 0 ≤ (weight r x z - weight r y z) * (μ z - μ (σ z)) := by
    by_cases hz : z ∈ halfPlane e c
    · exact mul_nonneg (sub_nonneg.mpr (hw z hz)) (sub_nonneg.mpr (hg z hz))
    · have hσz := reflection_mem_of_not_mem e c hz
      have hgw := hg (σ z) hσz
      have hww := hw (σ z) hσz
      simp only [σ, reflection_involutive] at hgw
      have hxw : weight r x (σ z) = weight r y z := weight_reflection e c r x z
      have hyw : weight r y (σ z) = weight r x z := by
        rw [weight_reflection]
        simp only [y, σ, reflection_involutive]
      rw [hxw, hyw] at hww
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hww) (sub_nonpos.mpr hgw)
  have hσμ : MemLp (fun z => μ (σ z)) 1 volume :=
    hμ.comp_measurePreserving (reflection_measurePreserving e c)
  have hxμ := integrable_row hμ r x
  have hyμ := integrable_row hμ r y
  have hxσ := integrable_row hσμ r x
  have hyσ := integrable_row hσμ r y
  have hgain : Integrable (fun z => (weight r x z - weight r y z) * (μ z - μ (σ z))) volume := by
    apply (((hxμ.sub hyμ).sub hxσ).add hyσ).congr
    exact Eventually.of_forall fun z => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring
  have hidentity : (∫ z : Plane, (weight r x z - weight r y z) * (μ z - μ (σ z))) =
      2 * (average μ r x - average μ r y) := by
    have heq : (fun z => (weight r x z - weight r y z) * (μ z - μ (σ z))) =
        fun z => ((weight r x z * μ z - weight r y z * μ z) - weight r x z * μ (σ z)) +
          weight r y z * μ (σ z) := by funext z; ring
    have hsub : Integrable (fun z => weight r x z * μ z - weight r y z * μ z) volume := hxμ.sub hyμ
    have hsub' : Integrable (fun z => (weight r x z * μ z - weight r y z * μ z) -
        weight r x z * μ (σ z)) volume := hsub.sub hxσ
    rw [heq, integral_add hsub' hyσ, integral_sub hsub hxσ, integral_sub hxμ hyμ,
      integral_reflected_row e c r hμ x, integral_reflected_row e c r hμ y]
    have hyσx : reflection e c y = x := reflection_involutive e c x
    rw [hyσx]
    change average μ r x - average μ r y - average μ r y + average μ r x = _
    ring
  have hn : 0 ≤ ∫ z : Plane, (weight r x z - weight r y z) * (μ z - μ (σ z)) :=
    integral_nonneg hsign
  rw [hidentity] at hn
  linarith

theorem antitone_of_norm_lt {μ : Plane → ℝ} (hμ : MemLp μ 1 volume)
    (horder : ∀ x y : Plane, ‖x‖ ≤ ‖y‖ → μ y ≤ μ x) (r : ℝ) {x y : Plane}
    (hxy : ‖x‖ < ‖y‖) : average μ r y ≤ average μ r x := by
  obtain ⟨e, c, hc, hx, hσ⟩ := exists_inward_reflection hxy
  simpa only [hσ] using average_order_of_reflection hμ horder e hc.le r hx.le

theorem abs_average_le {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (r : ℝ) (x : Plane) :
    |average μ r x| ≤ (eLpNorm μ 1 volume).toReal := by
  rw [← Real.norm_eq_abs, ← Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal hμ]
  apply norm_integral_le_of_norm_le (memLp_one_iff_integrable.mp hμ).norm
  exact Eventually.of_forall fun z => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_weight_le r x z) (norm_nonneg _)).trans_eq (one_mul _)

/-- The translated boundary circle is genuinely null. A fixed L1
majorant then gives continuity of the actual integral at every center. -/
theorem continuous_average {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (r : ℝ) :
    Continuous (average μ r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated
    (Eventually.of_forall fun w => (integrable_row hμ r w).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall fun z => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_weight_le r w z) (norm_nonneg _)).trans_eq (one_mul _))
    (memLp_one_iff_integrable.mp hμ).norm
  have hnull : ∀ᵐ z ∂(volume : Measure Plane), z ∉ Metric.sphere x r :=
    compl_mem_ae_iff.mpr (addHaar_sphere volume x r)
  filter_upwards [hnull] with z hz
  have hne : dist x z ≠ r := by simpa only [Metric.mem_sphere, dist_comm] using hz
  have heq : (fun w => weight r w z) =ᶠ[𝓝 x] fun _ => weight r x z := by
    by_cases hin : dist x z < r
    · filter_upwards [(continuousAt_id.dist continuousAt_const).eventually (gt_mem_nhds hin)] with w hw
      dsimp only [id_eq] at hw
      simp only [weight, if_pos hin, if_pos hw]
    · have hout : r < dist x z := lt_of_le_of_ne (le_of_not_gt hin) hne.symm
      filter_upwards [(continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds hout)] with w hw
      dsimp only [id_eq] at hw
      simp only [weight, if_neg hin, if_neg hw.not_gt]
  have hc : ContinuousAt (fun w => weight r w z) x :=
    tendsto_const_nhds.congr' heq.symm
  exact hc.mul continuousAt_const

theorem polarized_average {μ : Plane → ℝ} (hμ : MemLp μ 1 volume)
    (horder : ∀ x y : Plane, ‖x‖ ≤ ‖y‖ → μ y ≤ μ x)
    (r : ℝ) (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c) :
    polarized e c (average μ r) = average μ r := by
  funext x
  by_cases hx : x ∈ halfPlane e c
  · rw [polarized_of_mem e c (average μ r) hx]
    exact max_eq_left (average_order_of_reflection hμ horder e hc r hx)
  · have hh := average_order_of_reflection hμ horder e hc r (reflection_mem_of_not_mem e c hx)
    rw [polarized, if_neg hx]
    apply min_eq_left
    simpa only [reflection_involutive] using hh

theorem antitone_of_norm_le {μ : Plane → ℝ} (hμ : MemLp μ 1 volume)
    (horder : ∀ x y : Plane, ‖x‖ ≤ ‖y‖ → μ y ≤ μ x) (r : ℝ) {x y : Plane}
    (hxy : ‖x‖ ≤ ‖y‖) : average μ r y ≤ average μ r x :=
  PolarizationRadial.antitone_of_norm_le (continuous_average hμ r)
    (fun e _ hc => polarized_average hμ horder r e hc.le) hxy

end EulerLean.Patch.BallConvolutionOrder
