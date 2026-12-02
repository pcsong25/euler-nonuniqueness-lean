import EulerLean.Euler.CanonicalFarIntegrability

/-!
# Genuine finite kinetic energy from zero total circulation

Source: Section7.1, PDFp76, where the cluster energy is
`(4π)⁻¹ ‖K * ω‖₂²`. The kernel has no `1/(2π)` factor. Actual zero
circulation is used inside absolutely convergent integrals to subtract
the constant kernel value. Compact essential support then gives true
inverse-square decay, whose square has the already proved finite
exterior integral `π/S²`. No kinetic/log-energy integration-by-parts
identity, Fourier identification, or general global-L2 assertion is used.
-/

noncomputable section

namespace EulerLean.Euler.NeutralCanonicalL2

open MeasureTheory Measure Set Filter CanonicalGlobalLp CanonicalFarIntegrability
open scoped ENNReal Topology

/-- The exact physical kernel difference has one extra inverse-distance
factor when the source point remains inside half the observation radius. -/
theorem norm_kernel_difference_far {R : ℝ} {x y : Plane}
    (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ R) (hR : 2 * R ≤ ‖x‖) :
    ‖kernel (x - y) - kernel x‖ ≤ 2 * R / ‖x‖ ^ 2 := by
  by_cases hy0 : y = 0
  · subst y
    simp only [sub_zero, sub_self, norm_zero]
    have hR0 : 0 ≤ R := by simpa only [norm_zero] using hy
    exact div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR0) (sq_pos_of_pos hx).le
  have hg : ‖x - (x - y)‖ = ‖y‖ := by rw [sub_sub_cancel]
  have hb := norm_kernel_sub_le_two_dist_div_norm_sq (norm_pos_iff.mpr hy0) hg
    ((mul_le_mul_of_nonneg_left hy (by norm_num)).trans hR)
  rw [norm_sub_rev] at hb
  exact hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (by norm_num)) (sq_nonneg _))

/-- Genuine zero mass cancels the constant kernel value. Both integrals
on the right are absolutely integrable before subtraction is performed. -/
theorem canonicalVelocity_eq_integral_difference {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (hzero : (∫ y : Plane, ω y) = 0) (x : Plane) :
    Integrable (fun y : Plane => ω y • (kernel (x - y) - kernel x)) volume ∧
      canonicalVelocity ω x = ∫ y : Plane, ω y • (kernel (x - y) - kernel x) := by
  have hi := integrable_vorticity_smul_kernel_of_two_lt hq hω1 hωq x
  have hc := (memLp_one_iff_integrable.mp hω1).smul_const (kernel x)
  have hd : Integrable (fun y : Plane => ω y • (kernel (x - y) - kernel x)) volume :=
    (hi.sub hc).congr (Eventually.of_forall fun y => (smul_sub _ _ _).symm)
  refine ⟨hd, ?_⟩
  have heq : (∫ y : Plane, ω y • (kernel (x - y) - kernel x)) = canonicalVelocity ω x := by
    simp_rw [smul_sub]
    rw [integral_sub hi hc, integral_smul_const, hzero, zero_smul, sub_zero]
    rfl
  exact heq.symm

/-- Compact essential support and actual neutrality yield pointwise
inverse-square decay of the absolutely convergent canonical velocity. -/
theorem norm_canonicalVelocity_le_far {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (hzero : (∫ y : Plane, ω y) = 0)
    {R : ℝ} (hsupport : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    {x : Plane} (hx : 0 < ‖x‖) (hR : 2 * R ≤ ‖x‖) :
    ‖canonicalVelocity ω x‖ ≤ 2 * R * (eLpNorm ω 1 volume).toReal / ‖x‖ ^ 2 := by
  have hdiff := canonicalVelocity_eq_integral_difference hq hω1 hωq hzero x
  have hbound : ∀ᵐ y ∂(volume : Measure Plane),
      ‖ω y • (kernel (x - y) - kernel x)‖ ≤ (2 * R / ‖x‖ ^ 2) * ‖ω y‖ := by
    filter_upwards [hsupport] with y hy
    by_cases hzero : ω y = 0
    · simp only [hzero, zero_smul, norm_zero, mul_zero, le_refl]
    have hyR : ‖y‖ ≤ R := by
      by_contra hn
      exact hzero (hy (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn))
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_kernel_difference_far hx hyR hR)
      (abs_nonneg _)).trans_eq (mul_comm _ _)
  rw [hdiff.2]
  calc
    _ ≤ ∫ y : Plane, (2 * R / ‖x‖ ^ 2) * ‖ω y‖ :=
      norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp hω1).norm.const_mul _) hbound
    _ = _ := by
      rw [integral_const_mul, integral_norm_vorticity_eq_eLpNorm_one_toReal hω1]
      ring

/-- The radius is enlarged to max(R,0), so the conclusion also covers
empty support balls without adding a sign assumption on R. -/
def secondMomentBound (q M R : ℝ) : ℝ :=
  ((kernelConjugateConstant q + 1) * M) ^ 2 *
      (volume (Metric.closedBall (0 : Plane) (splittingRadius (max R 0)))).toReal +
    (2 * max R 0 * M) ^ 2 * (Real.pi / splittingRadius (max R 0) ^ 2)

theorem secondMomentBound_nonneg (q M R : ℝ) : 0 ≤ secondMomentBound q M R := by
  unfold secondMomentBound
  positivity

/-- The actual square is integrable before its integral is bounded.
Only q, the common true L1+Lq norm bound, and support radius enter. -/
theorem integral_norm_canonicalVelocity_sq_le {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (hzero : (∫ y : Plane, ω y) = 0) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    Integrable (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2) volume ∧
      (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 2) ≤ secondMomentBound q M R := by
  let S := splittingRadius (max R 0)
  let B := (kernelConjugateConstant q + 1) * M
  let D := 2 * max R 0 * M
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  have hSR : 2 * max R 0 ≤ S := le_max_right _ _
  have hsupport' : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (0 : Plane) (max R 0) → ω y = 0 := by
    filter_upwards [hsupport] with y hy
    exact fun hn => hy (fun hin => hn (Metric.closedBall_subset_closedBall (le_max_left _ _) hin))
  have hmass : (eLpNorm ω 1 volume).toReal ≤ M :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hM
  have hu (x : Plane) : ‖canonicalVelocity ω x‖ ≤ B :=
    norm_canonicalVelocity_le_of_norms_le hq hω1 hωq hM x
  have hmeas : AEStronglyMeasurable (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2) volume :=
    ((memLp_top_canonicalVelocity hq hω1 hωq).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hnearBound (x : Plane) : ‖canonicalVelocity ω x‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hu x) 2
  have hnearConst : IntegrableOn (fun _ : Plane => B ^ 2) (Metric.closedBall 0 S) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hnear : IntegrableOn (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2)
      (Metric.closedBall 0 S) volume := by
    apply hnearConst.mono' hmeas.restrict
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hnearBound x
  have hcomp : (Metric.closedBall (0 : Plane) S)ᶜ = {x : Plane | S < ‖x‖} := by
    ext x
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_ofPred_eq]
  obtain ⟨hfarBase, hfarIntegral⟩ := integral_norm_inv_four_exterior hS
  have hfarBound (x : Plane) (hx : S < ‖x‖) :
      ‖canonicalVelocity ω x‖ ^ 2 ≤ D ^ 2 * (‖x‖ ^ 4)⁻¹ := by
    have hxp := hS.trans hx
    have hv : ‖canonicalVelocity ω x‖ ≤ D / ‖x‖ ^ 2 :=
      (norm_canonicalVelocity_le_far hq hω1 hωq hzero hsupport' hxp (hSR.trans hx.le)).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmass (by positivity)) (sq_nonneg _))
    simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow, ← pow_mul, Nat.reduceMul] using
      pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hfarConst := hfarBase.const_mul (D ^ 2)
  have hfar : IntegrableOn (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2)
      {x : Plane | S < ‖x‖} volume := by
    apply hfarConst.mono' hmeas.restrict
    filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ioi)] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hfarBound x hx
  have hint : Integrable (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2) volume := by
    have hfar' : IntegrableOn (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2)
        (Metric.closedBall 0 S)ᶜ volume := by rw [hcomp]; exact hfar
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar'
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl measurableSet_closedBall hint, hcomp]
  apply add_le_add
  · calc
      _ ≤ ∫ _x : Plane in Metric.closedBall 0 S, B ^ 2 :=
        integral_mono_ae hnear hnearConst (Eventually.of_forall hnearBound)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_comm _ _
  · calc
      _ ≤ ∫ x : Plane in {x : Plane | S < ‖x‖}, D ^ 2 * (‖x‖ ^ 4)⁻¹ := by
        apply integral_mono_ae hfar hfarConst
        filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ioi)] with x hx
        exact hfarBound x hx
      _ = _ := by rw [integral_const_mul, hfarIntegral]

/-- Zero total circulation supplies genuine global L2 membership. -/
theorem memLp_two_canonicalVelocity {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (hzero : (∫ y : Plane, ω y) = 0) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    MemLp (canonicalVelocity ω) 2 volume := by
  have hint := (integral_norm_canonicalVelocity_sq_le hq hω1 hωq hzero le_rfl hsupport).1
  apply (integrable_norm_rpow_iff (memLp_top_canonicalVelocity hq hω1 hωq).aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at ⊢
  exact hint

def l2Bound (q M R : ℝ) : ℝ := 1 + secondMomentBound q M R ^ (1 / 2 : ℝ)

theorem l2Bound_pos (q M R : ℝ) : 0 < l2Bound q M R := by
  have hB := secondMomentBound_nonneg q M R
  unfold l2Bound
  positivity

/-- Finite L2 membership is proved before the actual real norm formula. -/
theorem eLpNorm_two_canonicalVelocity_toReal_le {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (hzero : (∫ y : Plane, ω y) = 0) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    (eLpNorm (canonicalVelocity ω) 2 volume).toReal ≤ l2Bound q M R := by
  have hm := memLp_two_canonicalVelocity hq hω1 hωq hzero hsupport
  have hb := (integral_norm_canonicalVelocity_sq_le hq hω1 hωq hzero hM hsupport).2
  have heq := eLpNorm_toReal_eq_integral_rpow (s := (2 : ℝ)) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hm)
  norm_num only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] at heq
  rw [heq]
  have hroot : (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      secondMomentBound q M R ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hb (by norm_num)
  exact hroot.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))

/-- One positive q/M/R constant is chosen before every neutral datum. -/
theorem exists_uniform_l2_bound (q : ℝ) (hq : 2 < q) (M R : ℝ) :
    ∃ C > 0, ∀ ω : Plane → ℝ, MemLp ω 1 volume → MemLp ω (ENNReal.ofReal q) volume →
      (∫ y : Plane, ω y) = 0 →
      (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M →
      (∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) →
      MemLp (canonicalVelocity ω) 2 volume ∧ (eLpNorm (canonicalVelocity ω) 2 volume).toReal ≤ C := by
  refine ⟨l2Bound q M R, l2Bound_pos q M R, fun ω hω1 hωq hzero hM hsupport => ?_⟩
  exact ⟨memLp_two_canonicalVelocity hq hω1 hωq hzero hsupport,
    eLpNorm_two_canonicalVelocity_toReal_le hq hω1 hωq hzero hM hsupport⟩

end EulerLean.Euler.NeutralCanonicalL2
