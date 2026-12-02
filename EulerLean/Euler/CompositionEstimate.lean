import EulerLean.Euler.CanonicalBounds

/-!
# The quantitative exceptional-set estimate for inverse compositions

Source: Lemma6.5, PDF p.66. The estimate splits an actual norm integral over a
measurable exceptional set. Its finite-norm formulation is proved after actual
integrability. It does not assume or prove rough inverse-flow compactness.
-/

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Split a genuine norm-power integral into a small error and a bounded
exceptional-set error. Both bounds may hold only almost everywhere. -/
theorem integral_norm_rpow_le_exceptional_set {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → E} (hf : AEStronglyMeasurable f μ) {S : Set α} (hS : MeasurableSet S)
    {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hsmall : ∀ᵐ x ∂μ, x ∉ S → ‖f x‖ ≤ a) (hbig : ∀ᵐ x ∂μ, ‖f x‖ ≤ b) :
    Integrable (fun x => ‖f x‖ ^ r) μ ∧
      (∫ x, ‖f x‖ ^ r ∂μ) ≤ (μ univ).toReal * a ^ r + (μ S).toReal * b ^ r := by
  have hmem : MemLp f (ENNReal.ofReal r) μ := MemLp.of_bound hf b hbig
  have hint : Integrable (fun x => ‖f x‖ ^ r) μ :=
    by simpa only [ENNReal.toReal_ofReal hr.le] using
      (integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mpr hmem
  have hSind : Integrable (S.indicator (fun _ : α => b ^ r)) μ :=
    (integrableOn_const (measure_ne_top μ S)).integrable_indicator hS
  have hmajor : Integrable (fun x => a ^ r + S.indicator (fun _ : α => b ^ r) x) μ :=
    integrable_const (a ^ r) |>.add hSind
  have hle : ∀ᵐ x ∂μ, ‖f x‖ ^ r ≤ a ^ r + S.indicator (fun _ : α => b ^ r) x := by
    filter_upwards [hsmall, hbig] with x hx hxb
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
      exact (Real.rpow_le_rpow (norm_nonneg _) hxb hr.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
    · rw [indicator_of_notMem hxs, add_zero]
      exact Real.rpow_le_rpow (norm_nonneg _) (hx hxs) hr.le
  refine ⟨hint, (integral_mono_ae hint hmajor hle).trans_eq ?_⟩
  rw [integral_add (integrable_const _) hSind, integral_const, integral_indicator_const _ hS]
  simp only [smul_eq_mul, measureReal_def]

/-- The actual finite real Lr norm satisfies the same r-th power estimate. -/
theorem eLpNorm_toReal_rpow_le_exceptional_set {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → E} (hf : AEStronglyMeasurable f μ) {S : Set α} (hS : MeasurableSet S)
    {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : ∀ᵐ x ∂μ, x ∉ S → ‖f x‖ ≤ a) (hbig : ∀ᵐ x ∂μ, ‖f x‖ ≤ b) :
    MemLp f (ENNReal.ofReal r) μ ∧
      (eLpNorm f (ENNReal.ofReal r) μ).toReal ^ r ≤
        (μ univ).toReal * a ^ r + (μ S).toReal * b ^ r := by
  have hmem : MemLp f (ENNReal.ofReal r) μ := MemLp.of_bound hf b hbig
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_toReal_eq_integral_rpow hr hmem,
    ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    div_mul_cancel₀ 1 hr.ne', Real.rpow_one]
  exact (integral_norm_rpow_le_exceptional_set hf hS hr ha hb hsmall hbig).2

/-- The explicit composition estimate in Lemma6.5 on a finite measure space.
The exceptional set is the actual set where the inverse arguments differ by ε. -/
theorem eLpNorm_composition_difference_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {F G : α → Plane} (hF : Measurable F) (hG : Measurable G)
    {g : Plane → E} {K : ℝ≥0} (hg : LipschitzWith K g)
    {C ε r : ℝ} (hC : 0 ≤ C) (hbound : ∀ y, ‖g y‖ ≤ C)
    (hε : 0 ≤ ε) (hr : 0 < r) :
    MemLp (fun x => g (F x) - g (G x)) (ENNReal.ofReal r) μ ∧
      (eLpNorm (fun x => g (F x) - g (G x)) (ENNReal.ofReal r) μ).toReal ^ r ≤
        (μ univ).toReal * ((K : ℝ) * ε) ^ r +
          (μ {x | ε < ‖F x - G x‖}).toReal * (2 * C) ^ r := by
  have hf : AEStronglyMeasurable (fun x => g (F x) - g (G x)) μ :=
    (hg.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable).sub
      (hg.continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
  have hS : MeasurableSet {x | ε < ‖F x - G x‖} :=
    (hF.sub hG).norm measurableSet_Ioi
  apply eLpNorm_toReal_rpow_le_exceptional_set hf hS hr (mul_nonneg K.coe_nonneg hε)
    (mul_nonneg (by norm_num) hC)
  · exact Filter.Eventually.of_forall fun x hx => by
      have hclose : ‖F x - G x‖ ≤ ε := le_of_not_gt hx
      have h := hg.dist_le_mul (F x) (G x)
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hclose K.coe_nonneg)
  · exact Filter.Eventually.of_forall fun x =>
      (norm_sub_le (g (F x)) (g (G x))).trans
        ((add_le_add (hbound (F x)) (hbound (G x))).trans_eq (by ring))

end EulerLean.Euler
