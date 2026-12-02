import EulerLean.Euler.CanonicalGlobalLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Actual global L4 canonical velocity and square/product L2 membership

The proved canonical far-field estimate and a genuine exterior polar integral
supply global L4 membership and a positive uniform bound depending only on
q>2, the common L1+Lq bound and the essential support radius. The actual
fourth power is proved integrable before the integral formula or finite-norm
bounds are used. This follows the radial method of `CanonicalGlobalLp`.

The square and coordinate products needed for an L2 pressure construction
are consequences of actual L4 membership. These are auxiliary pressure
prerequisites; they neither replace the source's L6 velocity/L3 pressure
bounds nor assert a momentum equation or a pressure reconstruction.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalFarIntegrability

open MeasureTheory Measure Set Filter CanonicalGlobalLp
open scoped ENNReal Topology

/-- The exact exterior inverse-fourth-power integral. Genuine radial
integrability follows from the one-dimensional `r^-3` integral first. -/
theorem integral_norm_inv_four_exterior {S : ℝ} (hS : 0 < S) :
    IntegrableOn (fun x : Plane ↦ (‖x‖ ^ 4)⁻¹) {x | S < ‖x‖} volume ∧
      (∫ x : Plane in {x | S < ‖x‖}, (‖x‖ ^ 4)⁻¹) = Real.pi / S ^ 2 := by
  let f : ℝ → ℝ := (Ioi S).indicator (fun r ↦ (r ^ 4)⁻¹)
  have hf : Measurable f := (measurable_id.pow_const (4 : ℕ)).inv.indicator measurableSet_Ioi
  have hradeq : (fun r : ℝ ↦ r * f r) = (Ioi S).indicator (fun r ↦ r ^ (-3 : ℝ)) := by
    funext r
    by_cases hr : S < r
    · simp only [f, indicator_of_mem (show r ∈ Ioi S from hr)]
      rw [Real.rpow_neg (by linarith : 0 ≤ r)]
      norm_num
      field_simp
    · simp only [f, indicator_of_notMem (show r ∉ Ioi S from hr), mul_zero]
  have hradint : IntegrableOn (fun r : ℝ ↦ r ^ (-3 : ℝ)) (Ioi S) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hS
  have hi : Integrable (fun r : ℝ ↦ r * f r) volume := by
    rw [hradeq]
    exact hradint.integrable_indicator measurableSet_Ioi
  have hplane : Integrable (fun x : Plane ↦ f ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure Plane)).mpr
    simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using hi.integrableOn
  have hset : MeasurableSet {x : Plane | S < ‖x‖} := measurable_norm measurableSet_Ioi
  have heq : (fun x : Plane ↦ f ‖x‖) =
      {x : Plane | S < ‖x‖}.indicator (fun x ↦ (‖x‖ ^ 4)⁻¹) := by
    funext x
    by_cases hx : S < ‖x‖ <;> simp only [f, indicator, mem_Ioi, mem_ofPred_eq, hx, ↓reduceIte]
  have hint : IntegrableOn (fun x : Plane ↦ (‖x‖ ^ 4)⁻¹) {x | S < ‖x‖} volume := by
    rw [heq] at hplane
    exact (integrable_indicator_iff hset).mp hplane
  refine ⟨hint, ?_⟩
  have hpolar := integral_radial_complex hf hplane
  rw [heq, integral_indicator hset, hradeq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (show Ioi S ⊆ Ioi (0 : ℝ) from fun _ hr ↦ hS.trans hr)] at hpolar
  rw [hpolar, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hS]
  norm_num only [show (-3 : ℝ) + 1 = -2 by norm_num]
  rw [Real.rpow_neg hS.le]
  norm_num
  ring

/-- A bound for the actual integral of the fourth power. Its only parameters
are the real exponent, common norm bound, and common support radius. -/
def fourthMomentBound (q M R : ℝ) : ℝ :=
  ((kernelConjugateConstant q + 1) * M) ^ 4 *
      (volume (Metric.closedBall (0 : Plane) (splittingRadius R))).toReal +
    (2 * M) ^ 4 * (Real.pi / splittingRadius R ^ 2)

theorem fourthMomentBound_nonneg (q M R : ℝ) : 0 ≤ fourthMomentBound q M R := by
  unfold fourthMomentBound
  positivity

/-- Real `L1 ∩ Lq` vorticity with a common essential support ball gives a
genuinely integrable fourth velocity power and a datum-independent bound. -/
theorem integral_norm_canonicalVelocity_pow_four_le {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    Integrable (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 4) volume ∧
      (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 4) ≤ fourthMomentBound q M R := by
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
  have hmeas : AEStronglyMeasurable (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 4) volume :=
    ((memLp_top_canonicalVelocity hq hω1 hωq).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hnearBound (x : Plane) : ‖canonicalVelocity ω x‖ ^ 4 ≤ B ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (hu x) 4
  have hnearConst : IntegrableOn (fun _ : Plane ↦ B ^ 4) (Metric.closedBall 0 S) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hnear : IntegrableOn (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 4)
      (Metric.closedBall 0 S) volume := by
    apply hnearConst.mono' hmeas.restrict
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hnearBound x
  have hcomp : (Metric.closedBall (0 : Plane) S)ᶜ = {x : Plane | S < ‖x‖} := by
    ext x
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_ofPred_eq]
  obtain ⟨hfarBase, hfarIntegral⟩ := integral_norm_inv_four_exterior hS
  have hfarBound (x : Plane) (hx : S < ‖x‖) :
      ‖canonicalVelocity ω x‖ ^ 4 ≤ (2 * M) ^ 4 * (‖x‖ ^ 4)⁻¹ := by
    have hxp := hS.trans hx
    have hv : ‖canonicalVelocity ω x‖ ≤ 2 * M / ‖x‖ :=
      (norm_canonicalVelocity_le_far hω1 hsupport hxp (hSR.trans hx.le)).2.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by norm_num)) hxp.le)
    simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hv 4
  have hfarConst := hfarBase.const_mul ((2 * M) ^ 4)
  have hfar : IntegrableOn (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 4)
      {x : Plane | S < ‖x‖} volume := by
    apply hfarConst.mono' hmeas.restrict
    filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ioi)] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hfarBound x hx
  have hint : Integrable (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 4) volume := by
    have hfar' : IntegrableOn (fun x : Plane ↦ ‖canonicalVelocity ω x‖ ^ 4)
        (Metric.closedBall 0 S)ᶜ volume := by rw [hcomp]; exact hfar
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar'
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl measurableSet_closedBall hint, hcomp]
  apply add_le_add
  · calc
      _ ≤ ∫ _x : Plane in Metric.closedBall 0 S, B ^ 4 :=
        integral_mono_ae hnear hnearConst (Eventually.of_forall hnearBound)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_comm _ _
  · calc
      _ ≤ ∫ x : Plane in {x : Plane | S < ‖x‖}, (2 * M) ^ 4 * (‖x‖ ^ 4)⁻¹ := by
        apply integral_mono_ae hfar hfarConst
        filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ioi)] with x hx
        exact hfarBound x hx
      _ = _ := by rw [integral_const_mul, hfarIntegral]

/-- Actual global velocity `L4` membership, without an `L∞`
vorticity assumption. Finiteness is proved before any `toReal` norm bound. -/
theorem memLp_four_canonicalVelocity {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    MemLp (canonicalVelocity ω) 4 volume := by
  have hint := (integral_norm_canonicalVelocity_pow_four_le hq hω1 hωq le_rfl hsupport).1
  apply (integrable_norm_rpow_iff (memLp_top_canonicalVelocity hq hω1 hωq).aestronglyMeasurable
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mp
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at ⊢
  exact hint

/-- A positive bound independent of the datum, even when the datum vanishes. -/
def l4Bound (q M R : ℝ) : ℝ := 1 + fourthMomentBound q M R ^ (1 / 4 : ℝ)

theorem l4Bound_pos (q M R : ℝ) : 0 < l4Bound q M R := by
  have hB := fourthMomentBound_nonneg q M R
  unfold l4Bound
  positivity

theorem eLpNorm_four_canonicalVelocity_toReal_le {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    (eLpNorm (canonicalVelocity ω) 4 volume).toReal ≤ l4Bound q M R := by
  have hm := memLp_four_canonicalVelocity hq hω1 hωq hsupport
  have hb := (integral_norm_canonicalVelocity_pow_four_le hq hω1 hωq hM hsupport).2
  have heq := eLpNorm_toReal_eq_integral_rpow (s := (4 : ℝ)) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hm)
  norm_num only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] at heq
  rw [heq]
  have hroot : (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      fourthMomentBound q M R ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hb (by norm_num)
  exact hroot.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))

/-- One positive `L4` constant is fixed before every real
vorticity representative satisfying the common norm and support bounds. -/
theorem exists_uniform_l4_bound (q : ℝ) (hq : 2 < q) (M R : ℝ) :
    ∃ C > 0, ∀ ω : Plane → ℝ, MemLp ω 1 volume → MemLp ω (ENNReal.ofReal q) volume →
      (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M →
      (∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) →
      MemLp (canonicalVelocity ω) 4 volume ∧ (eLpNorm (canonicalVelocity ω) 4 volume).toReal ≤ C := by
  refine ⟨l4Bound q M R, l4Bound_pos q M R, fun ω hω1 hωq hM hsupport ↦ ?_⟩
  exact ⟨memLp_four_canonicalVelocity hq hω1 hωq hsupport,
    eLpNorm_four_canonicalVelocity_toReal_le hq hω1 hωq hM hsupport⟩

section Powers

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}

/-- An actual fourth-integrable field has an actual square in L2. -/
theorem memLp_norm_square_of_memLp_four {u : α → E} (hu : MemLp u 4 μ) :
    MemLp (fun x ↦ ‖u x‖ ^ 2) 2 μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat,
    show (4 : ℝ≥0∞) / 2 = 2 from
      ((ENNReal.eq_div_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr (by norm_num)).symm]
    using hu.norm_rpow_div (2 : ℝ≥0∞)

/-- The square's norm is the square of the genuine L4 norm. -/
theorem eLpNorm_norm_square_eq (u : α → E) :
    eLpNorm (fun x ↦ ‖u x‖ ^ 2) 2 μ = eLpNorm u 4 μ ^ 2 := by
  have h := eLpNorm_norm_rpow (μ := μ) (p := (2 : ℝ≥0∞)) u (by norm_num : (0 : ℝ) < 2)
  simpa only [Real.rpow_ofNat, ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat,
    show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using h

theorem eLpNorm_norm_square_toReal_eq (u : α → E) :
    (eLpNorm (fun x ↦ ‖u x‖ ^ 2) 2 μ).toReal = (eLpNorm u 4 μ).toReal ^ 2 := by
  rw [eLpNorm_norm_square_eq, ENNReal.toReal_pow]

end Powers

section Coordinates

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → Plane}

/-- Hölder is used with the actual fourth-integrable real linear
coordinates; the product's L2 membership is a conclusion. -/
theorem memLp_two_linear_product_of_memLp_four (hu : MemLp u 4 μ)
    (l m : Plane →L[ℝ] ℝ) : MemLp (fun x ↦ l (u x) * m (u x)) 2 μ := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  exact (hu.continuousLinearMap_comp m).mul' (hu.continuousLinearMap_comp l)

/-- The physical Euclidean coordinates are the real basis 1,i, rather
than coordinates endowed with the product maximum norm. -/
theorem memLp_two_coordinate_product_of_memLp_four (hu : MemLp u 4 μ) (i j : Fin 2) :
    MemLp (fun x ↦ Complex.basisOneI.repr (u x) i * Complex.basisOneI.repr (u x) j) 2 μ := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  fin_cases i <;> fin_cases j
  · simpa [Complex.coe_basisOneI_repr] using (hu.re.mul' hu.re :
      MemLp (fun x ↦ (u x).re * (u x).re) 2 μ)
  · simpa [Complex.coe_basisOneI_repr] using (hu.im.mul' hu.re :
      MemLp (fun x ↦ (u x).re * (u x).im) 2 μ)
  · simpa [Complex.coe_basisOneI_repr] using (hu.re.mul' hu.im :
      MemLp (fun x ↦ (u x).im * (u x).re) 2 μ)
  · simpa [Complex.coe_basisOneI_repr] using (hu.im.mul' hu.im :
      MemLp (fun x ↦ (u x).im * (u x).im) 2 μ)

theorem abs_coordinate_le_norm (z : Plane) (i : Fin 2) : |Complex.basisOneI.repr z i| ≤ ‖z‖ := by
  fin_cases i
  · simpa [Complex.coe_basisOneI_repr] using Complex.abs_re_le_norm z
  · simpa [Complex.coe_basisOneI_repr] using Complex.abs_im_le_norm z

/-- Every physical velocity-product norm is bounded by the actual square
norm, so it has the same uniform bound as the L4 norm squared. -/
theorem eLpNorm_two_coordinate_product_toReal_le (hu : MemLp u 4 μ) (i j : Fin 2) :
    (eLpNorm (fun x ↦ Complex.basisOneI.repr (u x) i * Complex.basisOneI.repr (u x) j) 2 μ).toReal ≤
      (eLpNorm u 4 μ).toReal ^ 2 := by
  have hsq := memLp_norm_square_of_memLp_four hu
  have hle : eLpNorm (fun x ↦ Complex.basisOneI.repr (u x) i * Complex.basisOneI.repr (u x) j) 2 μ ≤
      eLpNorm (fun x ↦ ‖u x‖ ^ 2) 2 μ := by
    apply eLpNorm_mono_ae
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul (abs_coordinate_le_norm _ _) (abs_coordinate_le_norm _ _)
        (abs_nonneg _) (norm_nonneg _)
  exact (ENNReal.toReal_mono hsq.eLpNorm_lt_top.ne hle).trans_eq (eLpNorm_norm_square_toReal_eq u)

end Coordinates

/-- The canonical square and all physical coordinate products have actual
finite L2 norms, uniformly controlled using only q, M and R. -/
theorem canonical_square_and_products_memLp_two {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    MemLp (fun x ↦ ‖canonicalVelocity ω x‖ ^ 2) 2 volume ∧
      (eLpNorm (fun x ↦ ‖canonicalVelocity ω x‖ ^ 2) 2 volume).toReal ≤ l4Bound q M R ^ 2 ∧
      ∀ i j : Fin 2,
        MemLp (fun x ↦ Complex.basisOneI.repr (canonicalVelocity ω x) i *
          Complex.basisOneI.repr (canonicalVelocity ω x) j) 2 volume ∧
        (eLpNorm (fun x ↦ Complex.basisOneI.repr (canonicalVelocity ω x) i *
          Complex.basisOneI.repr (canonicalVelocity ω x) j) 2 volume).toReal ≤ l4Bound q M R ^ 2 := by
  have hu := memLp_four_canonicalVelocity hq hω1 hωq hsupport
  have hb := eLpNorm_four_canonicalVelocity_toReal_le hq hω1 hωq hM hsupport
  have hb2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hb 2
  refine ⟨memLp_norm_square_of_memLp_four hu, ?_, fun i j ↦ ?_⟩
  · rw [eLpNorm_norm_square_toReal_eq]
    exact hb2
  · exact ⟨memLp_two_coordinate_product_of_memLp_four hu i j,
      (eLpNorm_two_coordinate_product_toReal_le hu i j).trans hb2⟩

end EulerLean.Euler.CanonicalFarIntegrability
