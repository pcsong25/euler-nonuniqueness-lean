import EulerLean.Euler.CanonicalVelocity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quantitative bounds for the actual canonical velocity

Source: the near/far splitting in Lemma 6.2, equation (6.5), PDF p. 64,
arXiv:2610.40553v1. The kernel retains the manuscript's normalization.

For every real `q > 2`, the actual convolution of real `L¹ ∩ L^q` vorticity
converges absolutely at every spatial point, is a.e. strongly measurable, and
belongs to `L∞`. Both bounds in (6.5) use the same explicit positive constant
depending only on `q`. The radius power follows from genuine kernel homogeneity
and two-dimensional Lebesgue dilation. The optimization includes zero-norm data.

This proves the velocity-bound component of Lemma 6.2. Bounded-vorticity Euler
existence, time continuity, support propagation, and the remaining Sobolev and
pressure bounds are separate obligations.
-/

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal

/-- The actual kernel is locally `L^s` for every positive exponent below two. -/
theorem memLp_kernel_ball_of_lt_two {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (r : ℝ) :
    MemLp kernel (ENNReal.ofReal s)
      ((volume : Measure Plane).restrict (Metric.ball 0 r)) := by
  apply (integrable_norm_rpow_iff measurable_kernel.aestronglyMeasurable.restrict
    (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top).mp
  simpa only [IntegrableOn, ENNReal.toReal_ofReal hs0.le] using
    integrableOn_norm_kernel_rpow hs2 r

/-- The conjugate exponent of a real `q > 2` is positive and subcritical. -/
theorem conjugateExponent_subcritical {q : ℝ} (hq : 2 < q) :
    0 < Real.conjExponent q ∧ Real.conjExponent q < 2 := by
  dsimp [Real.conjExponent]
  have hden : 0 < q - 1 := by linarith
  constructor
  · exact div_pos (by linarith) hden
  · apply (div_lt_iff₀ hden).mpr
    linarith

/-- `L¹ ∩ L^q`, with any real `q > 2`, gives pointwise absolute convergence of
the genuine whole-plane canonical integral. -/
theorem integrable_vorticity_smul_kernel_of_two_lt {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (x : Plane) :
    Integrable (fun y : Plane ↦ ω y • kernel (x - y)) volume := by
  let S : Set Plane := (fun y : Plane ↦ x - y) ⁻¹' Metric.ball 0 1
  have hS : MeasurableSet S :=
    (measurable_const.sub measurable_id) Metric.isOpen_ball.measurableSet
  have htranslation : MeasurePreserving (fun y : Plane ↦ x - y)
      ((volume : Measure Plane).restrict S)
      ((volume : Measure Plane).restrict (Metric.ball 0 1)) :=
    ((volume : Measure Plane).measurePreserving_sub_left x).restrict_preimage
      Metric.isOpen_ball.measurableSet
  have hs := conjugateExponent_subcritical hq
  have hkernel_near :=
    (memLp_kernel_ball_of_lt_two hs.1 hs.2 1).comp_measurePreserving htranslation
  have : ENNReal.HolderTriple (ENNReal.ofReal q)
      (ENNReal.ofReal (Real.conjExponent q)) 1 :=
    (Real.HolderConjugate.conjExponent (show 1 < q by linarith)).ennrealOfReal
  have hnear : IntegrableOn (fun y : Plane ↦ ω y • kernel (x - y)) S volume :=
    memLp_one_iff_integrable.mp (hkernel_near.smul (hωq.restrict S))
  have hfar_bound : ∀ᵐ y ∂((volume : Measure Plane).restrict Sᶜ),
      ‖kernel (x - y)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hS.compl] with y hy
    apply norm_kernel_le_one_of_one_le
    apply le_of_not_gt
    intro hn
    exact hy (by simpa only [S, mem_preimage, Metric.mem_ball, dist_zero_right] using hn)
  have hfar : IntegrableOn (fun y : Plane ↦ ω y • kernel (x - y)) Sᶜ volume :=
    (memLp_one_iff_integrable.mp hω1).integrableOn.smul_bdd 1
      (measurable_kernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict
      hfar_bound
  simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar

/-- Norm homogeneity of the normalized singular kernel under positive dilation. -/
theorem norm_kernel_pos_smul {r : ℝ} (hr : 0 < r) (z : Plane) :
    ‖kernel (r • z)‖ = r⁻¹ * ‖kernel z‖ := by
  rw [norm_kernel, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev, norm_kernel]
  ring

/-- The exact two-dimensional scaling of the genuine local kernel-power integral. -/
theorem integral_norm_kernel_rpow_ball_scale (s : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ z in Metric.ball (0 : Plane) r, ‖kernel z‖ ^ s) =
      r ^ (2 - s) * ∫ z in Metric.ball (0 : Plane) 1, ‖kernel z‖ ^ s := by
  have h := (volume : Measure Plane).setIntegral_comp_smul_of_pos
    (fun z : Plane ↦ ‖kernel z‖ ^ s) (Metric.ball 0 1) hr
  rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one,
    Complex.finrank_real_complex, smul_eq_mul] at h
  have hscale (z : Plane) : ‖kernel (r • z)‖ ^ s = r ^ (-s) * ‖kernel z‖ ^ s := by
    rw [norm_kernel_pos_smul hr, Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _),
      ← Real.rpow_neg_eq_inv_rpow]
  simp_rw [hscale] at h
  rw [integral_const_mul] at h
  simp only [Real.rpow_sub hr, Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc
    _ = r ^ 2 * ((r ^ 2)⁻¹ * ∫ z in Metric.ball (0 : Plane) r, ‖kernel z‖ ^ s) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    _ = _ := by rw [← h]; ring

/-- A real-expression version of an actual finite `L^s` seminorm. -/
theorem eLpNorm_toReal_eq_integral_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {s : ℝ} (hs : 0 < s)
    (hf : MemLp f (ENNReal.ofReal s) μ) :
    (eLpNorm f (ENNReal.ofReal s) μ).toReal = (∫ z, ‖f z‖ ^ s ∂μ) ^ (1 / s) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hs).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofReal hs.le, one_div]

/-- The local kernel `L^s` norm has exactly its Euclidean dilation exponent. -/
theorem eLpNorm_kernel_ball_toReal_scale {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    {r : ℝ} (hr : 0 < r) :
    (eLpNorm kernel (ENNReal.ofReal s)
      ((volume : Measure Plane).restrict (Metric.ball 0 r))).toReal =
      r ^ (2 / s - 1) * (eLpNorm kernel (ENNReal.ofReal s)
        ((volume : Measure Plane).restrict (Metric.ball 0 1))).toReal := by
  rw [eLpNorm_toReal_eq_integral_rpow hs0 (memLp_kernel_ball_of_lt_two hs0 hs2 r),
    eLpNorm_toReal_eq_integral_rpow hs0 (memLp_kernel_ball_of_lt_two hs0 hs2 1),
    integral_norm_kernel_rpow_ball_scale s hr,
    Real.mul_rpow (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul hr.le]
  congr 2
  field_simp

/-- The finite, datum-independent near-kernel constant for `q > 2`. -/
noncomputable def kernelConjugateConstant (q : ℝ) : ℝ :=
  (eLpNorm kernel (ENNReal.ofReal (Real.conjExponent q))
    ((volume : Measure Plane).restrict (Metric.ball 0 1))).toReal

theorem kernelConjugateConstant_nonneg (q : ℝ) : 0 ≤ kernelConjugateConstant q :=
  ENNReal.toReal_nonneg

theorem conjugateExponent_scaling {q : ℝ} (hq : 2 < q) :
    2 / Real.conjExponent q - 1 = 1 - 2 / q := by
  dsimp [Real.conjExponent]
  field_simp
  ring

/-- The near-kernel constant is defined using the actual local seminorm;
its dependence on the radius is proved, rather than postulated. -/
theorem eLpNorm_kernel_conjugate_ball_toReal {q : ℝ} (hq : 2 < q)
    {r : ℝ} (hr : 0 < r) :
    (eLpNorm kernel (ENNReal.ofReal (Real.conjExponent q))
      ((volume : Measure Plane).restrict (Metric.ball 0 r))).toReal =
      r ^ (1 - 2 / q) * kernelConjugateConstant q := by
  rw [eLpNorm_kernel_ball_toReal_scale (conjugateExponent_subcritical hq).1
    (conjugateExponent_subcritical hq).2 hr, conjugateExponent_scaling hq]
  rfl

theorem norm_integral_le_eLpNorm_one_toReal {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (f : α → E) :
    ‖∫ z, f z ∂μ‖ ≤ (eLpNorm f 1 μ).toReal := by
  simpa only [eLpNorm_one_eq_lintegral_enorm, ofReal_norm] using
    norm_integral_le_lintegral_norm f

/-- The actual normalized canonical velocity satisfies the manuscript's
near/far estimate, uniformly in the evaluation point and for every radius. -/
theorem norm_canonicalVelocity_le_near_far {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (x : Plane)
    {r : ℝ} (hr : 0 < r) :
    ‖canonicalVelocity ω x‖ ≤
      kernelConjugateConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal *
        r ^ (1 - 2 / q) + (eLpNorm ω 1 volume).toReal / r := by
  let S : Set Plane := (fun y : Plane ↦ x - y) ⁻¹' Metric.ball 0 r
  let μS : Measure Plane := (volume : Measure Plane).restrict S
  have hS : MeasurableSet S :=
    (measurable_const.sub measurable_id) Metric.isOpen_ball.measurableSet
  have htranslation : MeasurePreserving (fun y : Plane ↦ x - y) μS
      ((volume : Measure Plane).restrict (Metric.ball 0 r)) :=
    ((volume : Measure Plane).measurePreserving_sub_left x).restrict_preimage
      Metric.isOpen_ball.measurableSet
  have hK := memLp_kernel_ball_of_lt_two (conjugateExponent_subcritical hq).1
    (conjugateExponent_subcritical hq).2 r
  have hKx := hK.comp_measurePreserving htranslation
  have hωS : MemLp ω (ENNReal.ofReal q) μS := hωq.restrict S
  have : ENNReal.HolderTriple (ENNReal.ofReal q)
      (ENNReal.ofReal (Real.conjExponent q)) 1 :=
    (Real.HolderConjugate.conjExponent (show 1 < q by linarith)).ennrealOfReal
  have hnear : ‖∫ y in S, ω y • kernel (x - y)‖ ≤
      kernelConjugateConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal *
        r ^ (1 - 2 / q) := by
    calc
      _ ≤ (eLpNorm (ω • fun y : Plane ↦ kernel (x - y)) 1 μS).toReal :=
        norm_integral_le_eLpNorm_one_toReal _
      _ ≤ (eLpNorm ω (ENNReal.ofReal q) μS).toReal *
          (eLpNorm (fun y : Plane ↦ kernel (x - y))
            (ENNReal.ofReal (Real.conjExponent q)) μS).toReal := by
        rw [← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hωS.eLpNorm_ne_top hKx.eLpNorm_ne_top)
          (eLpNorm_smul_le_mul_eLpNorm hKx.aestronglyMeasurable hωS.aestronglyMeasurable)
      _ ≤ (eLpNorm ω (ENNReal.ofReal q) volume).toReal *
          (eLpNorm (fun y : Plane ↦ kernel (x - y))
            (ENNReal.ofReal (Real.conjExponent q)) μS).toReal := by
        apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
        exact ENNReal.toReal_mono hωq.eLpNorm_ne_top
          (eLpNorm_mono_measure ω Measure.restrict_le_self)
      _ = _ := by
        have heq : eLpNorm (fun y : Plane ↦ kernel (x - y))
            (ENNReal.ofReal (Real.conjExponent q)) μS =
            eLpNorm kernel (ENNReal.ofReal (Real.conjExponent q))
              ((volume : Measure Plane).restrict (Metric.ball 0 r)) := by
          simpa only [Function.comp_def] using
            eLpNorm_comp_measurePreserving hK.aestronglyMeasurable htranslation
        rw [heq, eLpNorm_kernel_conjugate_ball_toReal hq hr]
        ring
  have hint := integrable_vorticity_smul_kernel_of_two_lt hq hω1 hωq x
  have hωint : Integrable ω volume := memLp_one_iff_integrable.mp hω1
  have hfar_point : ∀ᵐ y ∂((volume : Measure Plane).restrict Sᶜ),
      ‖ω y • kernel (x - y)‖ ≤ ‖ω y‖ * r⁻¹ := by
    filter_upwards [ae_restrict_mem hS.compl] with y hy
    have hn : r ≤ ‖x - y‖ := by
      apply le_of_not_gt
      intro hn
      exact hy (by simpa only [S, mem_preimage, Metric.mem_ball, dist_zero_right] using hn)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_kernel]
    simpa only [one_div] using one_div_le_one_div_of_le hr hn
  have hfar : ‖∫ y in Sᶜ, ω y • kernel (x - y)‖ ≤
      (eLpNorm ω 1 volume).toReal / r := by
    calc
      _ ≤ ∫ y in Sᶜ, ‖ω y • kernel (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Sᶜ, ‖ω y‖ * r⁻¹ :=
        integral_mono_ae hint.integrableOn.norm (hωint.norm.integrableOn.mul_const _) hfar_point
      _ = (∫ y in Sᶜ, ‖ω y‖) * r⁻¹ := integral_mul_const _ _
      _ ≤ (∫ y, ‖ω y‖) * r⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hr.le)
        exact integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hωint.norm
      _ = _ := by
        have hnorm := eLpNorm_toReal_eq_integral_rpow (s := 1) (by norm_num)
          (by simpa only [ENNReal.ofReal_one] using hω1)
        simpa [div_eq_mul_inv] using
          congrArg (fun z : ℝ ↦ z * r⁻¹) hnorm.symm
  unfold canonicalVelocity
  rw [← integral_add_compl hS hint]
  exact (norm_add_le _ _).trans (add_le_add hnear hfar)

/-- A zero a.e. datum has identically zero actual canonical convolution. -/
theorem canonicalVelocity_eq_zero_of_ae_zero {ω : Plane → ℝ}
    (hω : ω =ᵐ[volume] 0) (x : Plane) : canonicalVelocity ω x = 0 := by
  unfold canonicalVelocity
  calc
    _ = ∫ _ : Plane, (0 : Plane) := by
      apply integral_congr_ae
      filter_upwards [hω] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
    _ = 0 := integral_zero _ _

/-- Finiteness prevents a zero real-valued seminorm from hiding an infinite
seminorm. This is used for both zero cases in the optimized estimate. -/
theorem ae_zero_of_eLpNorm_toReal_eq_zero {ω : Plane → ℝ} {p : ℝ≥0∞}
    (hω : MemLp ω p volume) (hp : p ≠ 0) (hzero : (eLpNorm ω p volume).toReal = 0) :
    ω =ᵐ[volume] 0 := by
  apply (eLpNorm_eq_zero_iff hω.aestronglyMeasurable hp).mp
  exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hω.eLpNorm_ne_top

/-- The pointwise near/far bound gives the actual essential-supremum bound. -/
theorem eLpNorm_canonicalVelocity_top_le_near_far {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {r : ℝ} (hr : 0 < r) :
    eLpNorm (canonicalVelocity ω) ⊤ volume ≤ ENNReal.ofReal
      (kernelConjugateConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal *
        r ^ (1 - 2 / q) + (eLpNorm ω 1 volume).toReal / r) := by
  simpa using eLpNorm_le_of_ae_bound (p := ⊤) (μ := (volume : Measure Plane))
    (Filter.Eventually.of_forall fun x ↦
      norm_canonicalVelocity_le_near_far hq hω1 hωq x hr)

/-- The actual integral is an a.e. strongly measurable function of its evaluation
point. Its well-definedness under `L¹ ∩ L^q`, `q > 2`, is proved separately above. -/
theorem aestronglyMeasurable_canonicalVelocity {ω : Plane → ℝ}
    (hω : AEStronglyMeasurable ω (volume : Measure Plane)) :
    AEStronglyMeasurable (canonicalVelocity ω) volume := by
  have hωprod : AEStronglyMeasurable (fun xy : Plane × Plane ↦ ω xy.2)
      ((volume : Measure Plane).prod volume) := hω.comp_snd
  have hKprod : AEStronglyMeasurable (fun xy : Plane × Plane ↦ kernel (xy.1 - xy.2))
      ((volume : Measure Plane).prod volume) :=
    (measurable_kernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  exact (hωprod.smul hKprod).integral_prod_right'

/-- A radius-one specialization already supplies one speed bound depending only
on `q` and a common `L¹ + L^q` bound, independently of a finite approximation index. -/
theorem norm_canonicalVelocity_le_of_norms_le {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {M : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (x : Plane) :
    ‖canonicalVelocity ω x‖ ≤ (kernelConjugateConstant q + 1) * M := by
  have hC := kernelConjugateConstant_nonneg q
  have ha : 0 ≤ (eLpNorm ω 1 volume).toReal := ENNReal.toReal_nonneg
  have hb : 0 ≤ (eLpNorm ω (ENNReal.ofReal q) volume).toReal := ENNReal.toReal_nonneg
  calc
    _ ≤ kernelConjugateConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal +
        (eLpNorm ω 1 volume).toReal := by
      simpa using norm_canonicalVelocity_le_near_far hq hω1 hωq x (by norm_num : (0 : ℝ) < 1)
    _ ≤ (kernelConjugateConstant q + 1) * ((eLpNorm ω 1 volume).toReal +
        (eLpNorm ω (ENNReal.ofReal q) volume).toReal) := by
      nlinarith [mul_nonneg hC ha]
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by linarith)

/-- The boundedness conclusion is membership in the actual `L∞` space, with
measurability of the chosen canonical representative proved above. -/
theorem memLp_top_canonicalVelocity {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) :
    MemLp (canonicalVelocity ω) ⊤ volume := by
  apply memLp_top_of_bound (aestronglyMeasurable_canonicalVelocity hω1.aestronglyMeasurable)
    ((kernelConjugateConstant q + 1) * ((eLpNorm ω 1 volume).toReal +
      (eLpNorm ω (ENNReal.ofReal q) volume).toReal))
  exact Filter.Eventually.of_forall fun x ↦ norm_canonicalVelocity_le_of_norms_le
    hq hω1 hωq le_rfl x

/-- The Definition 1.1 canonical-integral condition at every physical time,
now available for every real `q > 2`. -/
theorem isCanonicalVelocity_of_memLp_one_of_two_lt {q : ℝ} (hq : 2 < q)
    {ω : ℝ → Plane → ℝ} (hω1 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (hωq : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) (ENNReal.ofReal q) volume) :
    IsCanonicalVelocity ω (fun t ↦ canonicalVelocity (ω t)) := by
  intro t ht
  exact Filter.Eventually.of_forall fun x ↦
    ⟨integrable_vorticity_smul_kernel_of_two_lt hq (hω1 t ht) (hωq t ht) x, rfl⟩

/-- The estimate transfers to any a.e. representative satisfying the actual
canonical-velocity condition. -/
theorem IsCanonicalVelocity.eLpNorm_top_le_near_far {q : ℝ} (hq : 2 < q)
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} (hcanonical : IsCanonicalVelocity ω u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hω1 : MemLp (ω t) 1 volume)
    (hωq : MemLp (ω t) (ENNReal.ofReal q) volume) {r : ℝ} (hr : 0 < r) :
    eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal
      (kernelConjugateConstant q * (eLpNorm (ω t) (ENNReal.ofReal q) volume).toReal *
        r ^ (1 - 2 / q) + (eLpNorm (ω t) 1 volume).toReal / r) := by
  have heq : u t =ᵐ[volume] canonicalVelocity (ω t) := by
    filter_upwards [hcanonical t ht] with x hx
    exact hx.2
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_canonicalVelocity_top_le_near_far hq hω1 hωq hr

/-- The two balancing identities used in the manuscript's radius choice. -/
theorem near_far_balance_identities {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    b * (a / b) ^ (1 - d) = a ^ (1 - d) * b ^ d ∧
      a / (a / b) ^ d = a ^ (1 - d) * b ^ d := by
  constructor
  · rw [Real.div_rpow ha.le hb.le]
    have hratio : b / b ^ (1 - d) = b ^ d := by
      apply (div_eq_iff (Real.rpow_pos_of_pos hb (1 - d)).ne').mpr
      rw [← Real.rpow_add hb, show d + (1 - d) = 1 by ring, Real.rpow_one]
    calc
      _ = a ^ (1 - d) * (b / b ^ (1 - d)) := by ring
      _ = _ := by rw [hratio]
  · rw [Real.div_rpow ha.le hb.le, div_div_eq_mul_div]
    calc
      _ = (a / a ^ d) * b ^ d := by ring
      _ = _ := by rw [Real.rpow_sub ha, Real.rpow_one]

/-- Scalar optimization for strictly positive norms. The zero-norm cases for
vorticity are handled by actual a.e. equality to zero below. -/
theorem near_far_optimized_of_pos {q a b C U : ℝ} (hq : 2 < q) (ha : 0 < a) (hb : 0 < b)
    (hU : ∀ r : ℝ, 0 < r → U ≤ C * b * r ^ (1 - 2 / q) + a / r) :
    U ≤ (C + 1) * a ^ ((q - 2) / (2 * q - 2)) * b ^ (q / (2 * q - 2)) := by
  let d : ℝ := q / (2 * q - 2)
  have hpower : d * (1 - 2 / q) = 1 - d := by
    dsimp [d]
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]
    ring
  have hsub : 1 - d = (q - 2) / (2 * q - 2) := by
    dsimp [d]
    field_simp [show q - 1 ≠ 0 by linarith]
    ring
  have hr : 0 < (a / b) ^ d := Real.rpow_pos_of_pos (div_pos ha hb) d
  have hnear : b * ((a / b) ^ d) ^ (1 - 2 / q) =
      a ^ ((q - 2) / (2 * q - 2)) * b ^ d := by
    rw [← Real.rpow_mul (div_nonneg ha.le hb.le), hpower,
      (near_far_balance_identities ha hb d).1, hsub]
  have hfar : a / (a / b) ^ d = a ^ ((q - 2) / (2 * q - 2)) * b ^ d := by
    rw [(near_far_balance_identities ha hb d).2, hsub]
  calc
    U ≤ C * b * ((a / b) ^ d) ^ (1 - 2 / q) + a / (a / b) ^ d := hU _ hr
    _ = (C + 1) * a ^ ((q - 2) / (2 * q - 2)) * b ^ d := by
      rw [mul_assoc C, hnear, hfar]
      ring
    _ = _ := rfl

/-- The optimized bound in (6.5), including both zero-norm cases. -/
theorem norm_canonicalVelocity_le_optimized {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (x : Plane) :
    ‖canonicalVelocity ω x‖ ≤
      (kernelConjugateConstant q + 1) *
        (eLpNorm ω 1 volume).toReal ^ ((q - 2) / (2 * q - 2)) *
        (eLpNorm ω (ENNReal.ofReal q) volume).toReal ^ (q / (2 * q - 2)) := by
  have hα : 0 < (q - 2) / (2 * q - 2) := div_pos (by linarith) (by linarith)
  have hβ : 0 < q / (2 * q - 2) := div_pos (by linarith) (by linarith)
  by_cases ha : (eLpNorm ω 1 volume).toReal = 0
  · have hzero := ae_zero_of_eLpNorm_toReal_eq_zero hω1 one_ne_zero ha
    simp [canonicalVelocity_eq_zero_of_ae_zero hzero x, ha, Real.zero_rpow hα.ne']
  by_cases hb : (eLpNorm ω (ENNReal.ofReal q) volume).toReal = 0
  · have hzero := ae_zero_of_eLpNorm_toReal_eq_zero hωq
      (ENNReal.ofReal_pos.mpr (show 0 < q by linarith)).ne' hb
    simp [canonicalVelocity_eq_zero_of_ae_zero hzero x, hb, Real.zero_rpow hβ.ne']
  exact near_far_optimized_of_pos hq (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha))
    (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb))
    (fun r hr ↦ norm_canonicalVelocity_le_near_far hq hω1 hωq x hr)

/-- One positive constant, chosen from `q` alone, works in both lines of (6.5). -/
noncomputable def canonicalVelocityBoundConstant (q : ℝ) : ℝ :=
  kernelConjugateConstant q + 1

theorem canonicalVelocityBoundConstant_pos (q : ℝ) : 0 < canonicalVelocityBoundConstant q := by
  have h := kernelConjugateConstant_nonneg q
  unfold canonicalVelocityBoundConstant
  linarith

/-- The first line of (6.5), using the same datum-independent constant as the
optimized second line. -/
theorem norm_canonicalVelocity_le_radius_bound {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (x : Plane)
    {r : ℝ} (hr : 0 < r) :
    ‖canonicalVelocity ω x‖ ≤
      canonicalVelocityBoundConstant q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal *
        r ^ (1 - 2 / q) + (eLpNorm ω 1 volume).toReal / r := by
  apply (norm_canonicalVelocity_le_near_far hq hω1 hωq x hr).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  unfold canonicalVelocityBoundConstant
  linarith

/-- The second line of (6.5), with the exact source exponents. -/
theorem norm_canonicalVelocity_le_interpolation_bound {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (x : Plane) :
    ‖canonicalVelocity ω x‖ ≤
      canonicalVelocityBoundConstant q *
        (eLpNorm ω 1 volume).toReal ^ ((q - 2) / (2 * q - 2)) *
        (eLpNorm ω (ENNReal.ofReal q) volume).toReal ^ (q / (2 * q - 2)) :=
  norm_canonicalVelocity_le_optimized hq hω1 hωq x

/-- The source `L∞` estimate for the actual canonical velocity. -/
theorem eLpNorm_canonicalVelocity_top_le_interpolation_bound {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) :
    eLpNorm (canonicalVelocity ω) ⊤ volume ≤ ENNReal.ofReal
      (canonicalVelocityBoundConstant q *
        (eLpNorm ω 1 volume).toReal ^ ((q - 2) / (2 * q - 2)) *
        (eLpNorm ω (ENNReal.ofReal q) volume).toReal ^ (q / (2 * q - 2))) := by
  simpa using eLpNorm_le_of_ae_bound (p := ⊤) (μ := (volume : Measure Plane))
    (Filter.Eventually.of_forall fun x ↦ norm_canonicalVelocity_le_interpolation_bound hq hω1 hωq x)

/-- The same bound as a real norm inequality; actual `L∞` finiteness and the
nonnegative right side justify taking `toReal`. -/
theorem eLpNorm_canonicalVelocity_top_toReal_le_interpolation_bound {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) :
    (eLpNorm (canonicalVelocity ω) ⊤ volume).toReal ≤
      canonicalVelocityBoundConstant q *
        (eLpNorm ω 1 volume).toReal ^ ((q - 2) / (2 * q - 2)) *
        (eLpNorm ω (ENNReal.ofReal q) volume).toReal ^ (q / (2 * q - 2)) := by
  have hnonneg : 0 ≤ canonicalVelocityBoundConstant q *
      (eLpNorm ω 1 volume).toReal ^ ((q - 2) / (2 * q - 2)) *
      (eLpNorm ω (ENNReal.ofReal q) volume).toReal ^ (q / (2 * q - 2)) := by
    exact mul_nonneg (mul_nonneg (canonicalVelocityBoundConstant_pos q).le
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNorm_canonicalVelocity_top_le_interpolation_bound hq hω1 hωq)

end EulerLean.Euler
