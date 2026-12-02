import EulerLean.Euler.CanonicalHolder
import Mathlib.Topology.MetricSpace.Holder

/-!
# A whole-plane Hölder modulus for the actual canonical velocity

The actual singular difference is split into a near ball and its complement.
The near kernels use their genuine subcritical conjugate norms on radii 2d
and 3d. The far difference uses the proved inverse-square exterior norm.
Every constant is fixed from q before the vorticity and the two points.
No L∞ vorticity bound or velocity-gradient estimate is assumed.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalHolderModulus

open Set Filter MeasureTheory CanonicalHolder
open scoped ENNReal NNReal Topology

theorem weighted_integral_le {q : ℝ} (hq : 2 < q) {μ : Measure Plane}
    {ω : Plane → ℝ} {g : Plane → Plane}
    (hω : MemLp ω (ENNReal.ofReal q) μ)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) μ) :
    Integrable (fun y => ω y • g y) μ ∧
      ‖∫ y, ω y • g y ∂μ‖ ≤
        (eLpNorm ω (ENNReal.ofReal q) μ).toReal *
          (eLpNorm g (ENNReal.ofReal (Real.conjExponent q)) μ).toReal := by
  have : ENNReal.HolderTriple (ENNReal.ofReal q)
      (ENNReal.ofReal (Real.conjExponent q)) 1 :=
    (Real.HolderConjugate.conjExponent (show 1 < q by linarith)).ennrealOfReal
  refine ⟨memLp_one_iff_integrable.mp (hg.smul hω), ?_⟩
  calc
    _ ≤ (eLpNorm (ω • g) 1 μ).toReal := norm_integral_le_eLpNorm_one_toReal _
    _ ≤ _ := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hω.eLpNorm_ne_top hg.eLpNorm_ne_top)
        (eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hω.aestronglyMeasurable)

/-- The actual near singular integral is bounded on any measurable subset
of a pole ball. The conjugate kernel norm is proved before Hölder is used. -/
theorem near_integral_le {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {S : Set Plane}
    (x : Plane) {r : ℝ} (hr : 0 < r) (hsub : S ⊆ Metric.ball x r) :
    IntegrableOn (fun y : Plane => ω y • kernel (x - y)) S volume ∧
      ‖∫ y in S, ω y • kernel (x - y)‖ ≤
        kernelConjugateConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal * r ^ (1 - 2 / q) := by
  have hK := memLp_kernel_ball_of_lt_two (conjugateExponent_subcritical hq).1
    (conjugateExponent_subcritical hq).2 r
  have hm := measurePreserving_sub_left_restrict_ball x r
  have hKx := hK.comp_measurePreserving hm
  have hμ : (volume : Measure Plane).restrict S ≤ volume.restrict (Metric.ball x r) :=
    Measure.restrict_mono hsub le_rfl
  have hKS := hKx.mono_measure hμ
  have hωS := hωq.restrict S
  have hw := weighted_integral_le hq hωS hKS
  refine ⟨hw.1, hw.2.trans ?_⟩
  have hωnorm : (eLpNorm ω (ENNReal.ofReal q) (volume.restrict S)).toReal ≤
      (eLpNorm ω (ENNReal.ofReal q) volume).toReal :=
    ENNReal.toReal_mono hωq.eLpNorm_ne_top (eLpNorm_mono_measure ω Measure.restrict_le_self)
  have hKnorm : (eLpNorm (fun y : Plane => kernel (x - y))
      (ENNReal.ofReal (Real.conjExponent q)) (volume.restrict S)).toReal ≤
      r ^ (1 - 2 / q) * kernelConjugateConstant q := by
    have heq := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (Real.conjExponent q))
      hK.aestronglyMeasurable hm
    have hle := ENNReal.toReal_mono hKx.eLpNorm_ne_top
      (eLpNorm_mono_measure (fun y : Plane => kernel (x - y)) hμ)
    rw [heq, eLpNorm_kernel_conjugate_ball_toReal hq hr] at hle
    exact hle
  calc
    _ ≤ (eLpNorm ω (ENNReal.ofReal q) volume).toReal *
        (r ^ (1 - 2 / q) * kernelConjugateConstant q) :=
      mul_le_mul hωnorm hKnorm ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = _ := by ring

theorem far_integral_le {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {x x' : Plane} {d : ℝ}
    (hd : 0 < d) (hgap : ‖x - x'‖ = d) :
    IntegrableOn (fun y : Plane => ω y • (kernel (x - y) - kernel (x' - y)))
        (Metric.ball x (2 * d))ᶜ volume ∧
      ‖∫ y in (Metric.ball x (2 * d))ᶜ, ω y • (kernel (x - y) - kernel (x' - y))‖ ≤
        (2 * tailConstant q) * (eLpNorm ω (ENNReal.ofReal q) volume).toReal * d ^ (1 - 2 / q) := by
  let S := (Metric.ball x (2 * d))ᶜ
  have hnorm (y : Plane) (hy : y ∈ S) : 2 * d ≤ ‖x - y‖ := by
    have h : 2 * d ≤ dist y x := le_of_not_gt hy
    simpa only [dist_eq_norm, norm_sub_rev] using h
  have hsub : S ⊆ {y : Plane | d < ‖x - y‖} := fun y hy => by
    change d < ‖x - y‖
    linarith [hnorm y hy]
  have hμ : (volume : Measure Plane).restrict S ≤ volume.restrict {y : Plane | d < ‖x - y‖} :=
    Measure.restrict_mono hsub le_rfl
  have htail := translated_inverseSquare_conjugate_exterior hq hd x
  have hTS := htail.1.mono_measure hμ
  have hdom := hTS.const_mul (2 * d)
  have hbound : ∀ᵐ y ∂((volume : Measure Plane).restrict S),
      ‖kernel (x - y) - kernel (x' - y)‖ ≤ 2 * d * inverseSquare (x - y) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy
    have hab : ‖(x - y) - (x' - y)‖ = d := by
      rw [show (x - y) - (x' - y) = x - x' by abel_nf]
      exact hgap
    simpa only [inverseSquare, div_eq_mul_inv] using
      norm_kernel_sub_le_two_dist_div_norm_sq hd hab (hnorm y hy)
  have hgm : AEStronglyMeasurable (fun y : Plane => kernel (x - y) - kernel (x' - y))
      ((volume : Measure Plane).restrict S) :=
    ((measurable_kernel.comp (measurable_const.sub measurable_id)).sub
      (measurable_kernel.comp (measurable_const.sub measurable_id))).aestronglyMeasurable.restrict
  have hg := hdom.mono' hgm hbound
  have hw := weighted_integral_le hq (hωq.restrict S) hg
  refine ⟨hw.1, hw.2.trans ?_⟩
  have hωnorm : (eLpNorm ω (ENNReal.ofReal q) (volume.restrict S)).toReal ≤
      (eLpNorm ω (ENNReal.ofReal q) volume).toReal :=
    ENNReal.toReal_mono hωq.eLpNorm_ne_top (eLpNorm_mono_measure ω Measure.restrict_le_self)
  have htailnorm : (eLpNorm (fun y : Plane => inverseSquare (x - y))
      (ENNReal.ofReal (Real.conjExponent q)) (volume.restrict S)).toReal ≤
      tailConstant q * d ^ (-2 / q) := by
    have h := ENNReal.toReal_mono htail.1.eLpNorm_ne_top
      (eLpNorm_mono_measure (fun y : Plane => inverseSquare (x - y)) hμ)
    exact h.trans_eq htail.2
  have hgnorm : (eLpNorm (fun y : Plane => kernel (x - y) - kernel (x' - y))
      (ENNReal.ofReal (Real.conjExponent q)) (volume.restrict S)).toReal ≤
      (2 * d) * (tailConstant q * d ^ (-2 / q)) := by
    have hle := ENNReal.toReal_mono hdom.eLpNorm_ne_top
      (eLpNorm_mono_ae (hbound.mono fun y hy => hy.trans (le_abs_self _)))
    have heq : (eLpNorm (fun y : Plane => 2 * d * inverseSquare (x - y))
        (ENNReal.ofReal (Real.conjExponent q)) (volume.restrict S)).toReal =
        (2 * d) * (eLpNorm (fun y : Plane => inverseSquare (x - y))
          (ENNReal.ofReal (Real.conjExponent q)) (volume.restrict S)).toReal := by
      change (eLpNorm ((2 * d) • (fun y : Plane => inverseSquare (x - y))) _ _).toReal = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (by positivity)]
    exact (hle.trans_eq heq).trans (mul_le_mul_of_nonneg_left htailnorm (by positivity))
  calc
    _ ≤ (eLpNorm ω (ENNReal.ofReal q) volume).toReal *
        ((2 * d) * (tailConstant q * d ^ (-2 / q))) :=
      mul_le_mul hωnorm hgnorm ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = _ := by
      rw [show 1 - 2 / q = 1 + (-2 / q) by ring, Real.rpow_add hd, Real.rpow_one]
      ring

theorem near_difference_integral_le {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {x x' : Plane} {d : ℝ}
    (hd : 0 < d) (hgap : ‖x - x'‖ = d) :
    IntegrableOn (fun y : Plane => ω y • (kernel (x - y) - kernel (x' - y)))
        (Metric.ball x (2 * d)) volume ∧
      ‖∫ y in Metric.ball x (2 * d), ω y • (kernel (x - y) - kernel (x' - y))‖ ≤
        (kernelConjugateConstant q * (2 ^ (1 - 2 / q) + 3 ^ (1 - 2 / q))) *
          (eLpNorm ω (ENNReal.ofReal q) volume).toReal * d ^ (1 - 2 / q) := by
  have hsub : Metric.ball x (2 * d) ⊆ Metric.ball x' (3 * d) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have htri : ‖y - x'‖ ≤ ‖y - x‖ + d := by
      simpa only [sub_add_sub_cancel, hgap] using norm_add_le (y - x) (x - x')
    linarith
  have hleft := near_integral_le hq hωq (S := Metric.ball x (2 * d)) x (show 0 < 2 * d by positivity) subset_rfl
  have hright := near_integral_le hq hωq x' (show 0 < 3 * d by positivity) hsub
  refine ⟨(hleft.1.sub hright.1).congr (Eventually.of_forall fun y => (smul_sub _ _ _).symm), ?_⟩
  have hsplit : (∫ y in Metric.ball x (2 * d), ω y • (kernel (x - y) - kernel (x' - y))) =
      (∫ y in Metric.ball x (2 * d), ω y • kernel (x - y)) -
        ∫ y in Metric.ball x (2 * d), ω y • kernel (x' - y) := by
    simpa only [smul_sub] using integral_sub hleft.1 hright.1
  rw [hsplit]
  calc
    _ ≤ ‖∫ y in Metric.ball x (2 * d), ω y • kernel (x - y)‖ +
        ‖∫ y in Metric.ball x (2 * d), ω y • kernel (x' - y)‖ := norm_sub_le _ _
    _ ≤ kernelConjugateConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal * (2 * d) ^ (1 - 2 / q) +
        kernelConjugateConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal * (3 * d) ^ (1 - 2 / q) :=
      add_le_add hleft.2 hright.2
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hd.le]
      ring

def holderConstant (q : ℝ) : ℝ :=
  kernelConjugateConstant q * (2 ^ (1 - 2 / q) + 3 ^ (1 - 2 / q)) + 2 * tailConstant q

theorem holderConstant_pos {q : ℝ} (hq : 2 < q) : 0 < holderConstant q := by
  have hnear : 0 ≤ kernelConjugateConstant q * (2 ^ (1 - 2 / q) + 3 ^ (1 - 2 / q)) :=
    mul_nonneg (kernelConjugateConstant_nonneg q) (by positivity)
  have htail := tailConstant_pos hq
  unfold holderConstant
  positivity

/-- The actual whole-plane canonical field has exponent 1−2/q. Its only
size factor is the true finite Lq vorticity norm. The L1 hypothesis ensures
the individual canonical integrals converge before they are subtracted. -/
theorem norm_canonicalVelocity_sub_le {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume) (x x' : Plane) :
    ‖canonicalVelocity ω x - canonicalVelocity ω x'‖ ≤
      holderConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal * ‖x - x'‖ ^ (1 - 2 / q) := by
  by_cases hxx' : x = x'
  · subst x'
    simp only [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (holderConstant_pos hq).le ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (by norm_num) _)
  have hd : 0 < ‖x - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx')
  have hid := canonical_difference_eq_integral hq hω1 hωq x x'
  have hnear := near_difference_integral_le hq hωq hd rfl
  have hfar := far_integral_le hq hωq hd rfl
  rw [hid.2, ← integral_add_compl Metric.isOpen_ball.measurableSet hid.1]
  calc
    _ ≤ ‖∫ y in Metric.ball x (2 * ‖x - x'‖), ω y • (kernel (x - y) - kernel (x' - y))‖ +
        ‖∫ y in (Metric.ball x (2 * ‖x - x'‖))ᶜ, ω y • (kernel (x - y) - kernel (x' - y))‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hnear.2 hfar.2).trans_eq (by unfold holderConstant; ring)

/-- One positive constant is selected from q before every vorticity and
both spatial points. The zero-distance case is included in the bound. -/
theorem exists_uniform_holder_constant (q : ℝ) (hq : 2 < q) :
    ∃ C > 0, ∀ ω : Plane → ℝ, MemLp ω 1 volume → MemLp ω (ENNReal.ofReal q) volume →
      ∀ x x' : Plane, ‖canonicalVelocity ω x - canonicalVelocity ω x'‖ ≤
        C * (eLpNorm ω (ENNReal.ofReal q) volume).toReal * ‖x - x'‖ ^ (1 - 2 / q) :=
  ⟨holderConstant q, holderConstant_pos hq, fun _ h1 hqω => norm_canonicalVelocity_sub_le hq h1 hqω⟩

theorem exponent_pos {q : ℝ} (hq : 2 < q) : 0 < 1 - 2 / q := by
  apply sub_pos.mpr
  exact (div_lt_one (by linarith : 0 < q)).mpr hq

/-- The numerical estimate is an actual global Hölder property in
mathlib's metric sense, not a supplied modulus structure field. -/
theorem holderWith_canonicalVelocity {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume) :
    HolderWith (⟨holderConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal,
      mul_nonneg (holderConstant_pos hq).le ENNReal.toReal_nonneg⟩ : ℝ≥0)
      (⟨1 - 2 / q, (exponent_pos hq).le⟩ : ℝ≥0) (canonicalVelocity ω) := by
  let A : ℝ≥0 := ⟨holderConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal,
    mul_nonneg (holderConstant_pos hq).le ENNReal.toReal_nonneg⟩
  let r : ℝ≥0 := ⟨1 - 2 / q, (exponent_pos hq).le⟩
  intro x x'
  change (↑(nndist (canonicalVelocity ω x) (canonicalVelocity ω x')) : ℝ≥0∞) ≤
    (↑A : ℝ≥0∞) * (↑(nndist x x') : ℝ≥0∞) ^ (r : ℝ)
  rw [← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  have h := norm_canonicalVelocity_sub_le hq hω1 hωq x x'
  rw [← dist_eq_norm, ← dist_eq_norm] at h
  exact_mod_cast h

theorem uniformContinuous_canonicalVelocity {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume) :
    UniformContinuous (canonicalVelocity ω) :=
  (holderWith_canonicalVelocity hq hω1 hωq).uniformContinuous (exponent_pos hq)

end EulerLean.Euler.CanonicalHolderModulus
