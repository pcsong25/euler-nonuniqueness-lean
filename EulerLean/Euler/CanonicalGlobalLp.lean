import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The actual global L6 canonical-velocity bound

Source: the velocity `L6` component of (6.3), Lemma6.2, PDFpp63–64.
Compact essential support and the actual `L1 ∩ Lq` bound, `q > 2`, give a
bounded velocity on a finite ball and the genuine `1/|x|` decay outside.
Absolute integrability is proved before the exterior polar integral is used.
The constants depend only on `q`, the initial norm bound, and support radius.
No vorticity `L∞` bound, Sobolev estimate, or pressure estimate is assumed.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalGlobalLp

open MeasureTheory Measure Set Filter
open scoped ENNReal Topology

/-- Compact essential support gives actual pointwise far-field decay of the
canonical integral. The support condition is used only on its conull set. -/
theorem norm_canonicalVelocity_le_far {ω : Plane → ℝ} (hω : MemLp ω 1 volume)
    {R : ℝ} (hsupport : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R → ω y = 0)
    {x : Plane} (hx : 0 < ‖x‖) (hR : 2 * R ≤ ‖x‖) :
    Integrable (fun y : Plane ↦ ω y • kernel (x - y)) volume ∧
      ‖canonicalVelocity ω x‖ ≤ 2 * (eLpNorm ω 1 volume).toReal / ‖x‖ := by
  have hbound : ∀ᵐ y ∂(volume : Measure Plane),
      ‖ω y • kernel (x - y)‖ ≤ (2 / ‖x‖) * ‖ω y‖ := by
    filter_upwards [hsupport] with y hy
    by_cases hzero : ω y = 0
    · simp only [hzero, zero_smul, norm_zero, mul_zero, le_refl]
    · have hyR : ‖y‖ ≤ R := by
        by_contra hn
        exact hzero (hy (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn))
      have hdist : ‖x‖ / 2 ≤ ‖x - y‖ := by
        linarith [norm_sub_norm_le x y]
      have hkernel : ‖kernel (x - y)‖ ≤ 2 / ‖x‖ := by
        rw [norm_kernel]
        have h := one_div_le_one_div_of_le (half_pos hx) hdist
        simpa only [one_div, inv_div] using h
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hkernel (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hi := (memLp_one_iff_integrable.mp hω).norm.const_mul (2 / ‖x‖)
  have hactual : Integrable (fun y : Plane ↦ ω y • kernel (x - y)) volume :=
    hi.mono' (hω.aestronglyMeasurable.smul
      (measurable_kernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) hbound
  refine ⟨hactual, ?_⟩
  calc
    ‖canonicalVelocity ω x‖ ≤ ∫ y : Plane, (2 / ‖x‖) * ‖ω y‖ :=
      norm_integral_le_of_norm_le hi hbound
    _ = _ := by
      rw [integral_const_mul, integral_norm_vorticity_eq_eLpNorm_one_toReal hω]
      ring

/-- The exact exterior inverse-sixth-power integral. Genuine radial
integrability follows from the one-dimensional `r^-5` integral first. -/
theorem integral_norm_inv_six_exterior {S : ℝ} (hS : 0 < S) :
    IntegrableOn (fun x : Plane ↦ (‖x‖ ^ 6)⁻¹) {x | S < ‖x‖} volume ∧
      (∫ x : Plane in {x | S < ‖x‖}, (‖x‖ ^ 6)⁻¹) = Real.pi / (2 * S ^ 4) := by
  let f : ℝ → ℝ := (Ioi S).indicator (fun r ↦ (r ^ 6)⁻¹)
  have hf : Measurable f := (measurable_id.pow_const (6 : ℕ)).inv.indicator measurableSet_Ioi
  have hradeq : (fun r : ℝ ↦ r * f r) = (Ioi S).indicator (fun r ↦ r ^ (-5 : ℝ)) := by
    funext r
    by_cases hr : S < r
    · simp only [f, indicator_of_mem (show r ∈ Ioi S from hr)]
      rw [Real.rpow_neg (by linarith : 0 ≤ r)]
      norm_num
      field_simp
    · simp only [f, indicator_of_notMem (show r ∉ Ioi S from hr), mul_zero]
  have hradint : IntegrableOn (fun r : ℝ ↦ r ^ (-5 : ℝ)) (Ioi S) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hS
  have hi : Integrable (fun r : ℝ ↦ r * f r) volume := by
    rw [hradeq]
    exact hradint.integrable_indicator measurableSet_Ioi
  have hplane : Integrable (fun x : Plane ↦ f ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure Plane)).mpr
    simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using hi.integrableOn
  have hset : MeasurableSet {x : Plane | S < ‖x‖} := measurable_norm measurableSet_Ioi
  have heq : (fun x : Plane ↦ f ‖x‖) =
      {x : Plane | S < ‖x‖}.indicator (fun x ↦ (‖x‖ ^ 6)⁻¹) := by
    funext x
    by_cases hx : S < ‖x‖ <;> simp only [f, indicator, mem_Ioi, mem_ofPred_eq, hx, ↓reduceIte]
  have hint : IntegrableOn (fun x : Plane ↦ (‖x‖ ^ 6)⁻¹) {x | S < ‖x‖} volume := by
    rw [heq] at hplane
    exact (integrable_indicator_iff hset).mp hplane
  refine ⟨hint, ?_⟩
  have hpolar := integral_radial_complex hf hplane
  rw [heq, integral_indicator hset, hradeq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (show Ioi S ⊆ Ioi (0 : ℝ) from fun _ hr ↦ hS.trans hr)] at hpolar
  rw [hpolar, integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hS]
  norm_num only [show (-5 : ℝ) + 1 = -4 by norm_num]
  rw [Real.rpow_neg hS.le]
  norm_num
  ring

/-- One positive splitting radius, fixed before the vorticity is quantified. -/
def splittingRadius (R : ℝ) : ℝ := max 1 (2 * R)

/-- A bound for the actual integral of the sixth power. Its only parameters
are the real exponent, common norm bound, and common support radius. -/
def sixthMomentBound (q M R : ℝ) : ℝ :=
  ((kernelConjugateConstant q + 1) * M) ^ 6 *
      (volume (Metric.closedBall (0 : Plane) (splittingRadius R))).toReal +
    (2 * M) ^ 6 * (Real.pi / (2 * splittingRadius R ^ 4))

theorem sixthMomentBound_nonneg (q M R : ℝ) : 0 ≤ sixthMomentBound q M R := by
  unfold sixthMomentBound
  positivity

/-- Real `L1 ∩ Lq` vorticity with a common essential support ball gives a
genuinely integrable sixth velocity power and a datum-independent bound. -/
theorem integral_norm_canonicalVelocity_pow_six_le {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    Integrable (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 6) volume ∧
      (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 6) ≤ sixthMomentBound q M R := by
  let S := splittingRadius R
  let B := (kernelConjugateConstant q + 1) * M
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have hSR : 2 * R ≤ S := le_max_right _ _
  have hM0 : 0 ≤ M :=
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM
  have hB : 0 ≤ B := mul_nonneg (by linarith [kernelConjugateConstant_nonneg q]) hM0
  have hmass : (eLpNorm ω 1 volume).toReal ≤ M :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hM
  have hu (x : Plane) : ‖canonicalVelocity ω x‖ ≤ B :=
    norm_canonicalVelocity_le_of_norms_le hq hω1 hωq hM x
  have hmeas : AEStronglyMeasurable (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 6) volume :=
    ((memLp_top_canonicalVelocity hq hω1 hωq).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hnearBound (x : Plane) : ‖canonicalVelocity ω x‖ ^ 6 ≤ B ^ 6 :=
    pow_le_pow_left₀ (norm_nonneg _) (hu x) 6
  have hnearConst : IntegrableOn (fun _ : Plane ↦ B ^ 6) (Metric.closedBall 0 S) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hnear : IntegrableOn (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 6)
      (Metric.closedBall 0 S) volume := by
    apply hnearConst.mono' hmeas.restrict
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hnearBound x
  have hcomp : (Metric.closedBall (0 : Plane) S)ᶜ = {x : Plane | S < ‖x‖} := by
    ext x
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_ofPred_eq]
  obtain ⟨hfarBase, hfarIntegral⟩ := integral_norm_inv_six_exterior hS
  have hfarBound (x : Plane) (hx : S < ‖x‖) :
      ‖canonicalVelocity ω x‖ ^ 6 ≤ (2 * M) ^ 6 * (‖x‖ ^ 6)⁻¹ := by
    have hxp := hS.trans hx
    have hv : ‖canonicalVelocity ω x‖ ≤ 2 * M / ‖x‖ :=
      (norm_canonicalVelocity_le_far hω1 hsupport hxp (hSR.trans hx.le)).2.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by norm_num)) hxp.le)
    simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hv 6
  have hfarConst := hfarBase.const_mul ((2 * M) ^ 6)
  have hfar : IntegrableOn (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 6)
      {x : Plane | S < ‖x‖} volume := by
    apply hfarConst.mono' hmeas.restrict
    filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ioi)] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hfarBound x hx
  have hint : Integrable (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 6) volume := by
    have hfar' : IntegrableOn (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 6)
        (Metric.closedBall 0 S)ᶜ volume := by rw [hcomp]; exact hfar
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar'
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl measurableSet_closedBall hint, hcomp]
  apply add_le_add
  · calc
      _ ≤ ∫ _x : Plane in Metric.closedBall 0 S, B ^ 6 :=
        integral_mono_ae hnear hnearConst (Eventually.of_forall hnearBound)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_comm _ _
  · calc
      _ ≤ ∫ x : Plane in {x : Plane | S < ‖x‖}, (2 * M) ^ 6 * (‖x‖ ^ 6)⁻¹ := by
        apply integral_mono_ae hfar hfarConst
        filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ioi)] with x hx
        exact hfarBound x hx
      _ = _ := by rw [integral_const_mul, hfarIntegral]

/-- The source's actual global velocity `L6` membership, without an `L∞`
vorticity assumption. Finiteness is proved before any `toReal` norm bound. -/
theorem memLp_six_canonicalVelocity {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    MemLp (canonicalVelocity ω) 6 volume := by
  have hint := (integral_norm_canonicalVelocity_pow_six_le hq hω1 hωq le_rfl hsupport).1
  apply (integrable_norm_rpow_iff (memLp_top_canonicalVelocity hq hω1 hωq).aestronglyMeasurable
    (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)).mp
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at ⊢
  exact hint

/-- A positive bound independent of the datum, even when the datum vanishes. -/
def l6Bound (q M R : ℝ) : ℝ := 1 + sixthMomentBound q M R ^ (1 / 6 : ℝ)

theorem l6Bound_pos (q M R : ℝ) : 0 < l6Bound q M R := by
  have hB := sixthMomentBound_nonneg q M R
  unfold l6Bound
  positivity

theorem eLpNorm_six_canonicalVelocity_toReal_le {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    (eLpNorm (canonicalVelocity ω) 6 volume).toReal ≤ l6Bound q M R := by
  have hm := memLp_six_canonicalVelocity hq hω1 hωq hsupport
  have hb := (integral_norm_canonicalVelocity_pow_six_le hq hω1 hωq hM hsupport).2
  have heq := eLpNorm_toReal_eq_integral_rpow (s := (6 : ℝ)) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hm)
  norm_num only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] at heq
  rw [heq]
  have hroot : (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      sixthMomentBound q M R ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hb (by norm_num)
  exact hroot.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))

/-- One positive source-compatible `L6` constant is fixed before every real
vorticity representative satisfying the common norm and support bounds. -/
theorem exists_uniform_l6_bound (q : ℝ) (hq : 2 < q) (M R : ℝ) :
    ∃ C > 0, ∀ ω : Plane → ℝ, MemLp ω 1 volume → MemLp ω (ENNReal.ofReal q) volume →
      (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M →
      (∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) →
      MemLp (canonicalVelocity ω) 6 volume ∧ (eLpNorm (canonicalVelocity ω) 6 volume).toReal ≤ C := by
  refine ⟨l6Bound q M R, l6Bound_pos q M R, fun ω hω1 hωq hM hsupport ↦ ?_⟩
  exact ⟨memLp_six_canonicalVelocity hq hω1 hωq hsupport,
    eLpNorm_six_canonicalVelocity_toReal_le hq hω1 hωq hM hsupport⟩

end EulerLean.Euler.CanonicalGlobalLp
