import EulerLean.Euler.BoundedEulerSupport
import EulerLean.Euler.StrongLpInterpolation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine spacetime-L2 vorticity and its common finite-norm bound

Source PDF64--65, weak vorticity extraction in Lemma6.3. The nonnegative
square integral is treated by actual Tonelli. The RAW product seminorm is
bounded and finite BEFORE product-L2 membership and any real norm follow.
For the actual constructed vorticity every joint and section premise is
discharged by its genuine joint AE measurability and MP norm conservation.

The finite initial carrier and common initial L1/Lq bound, q>=3, give one
finite L2 bound independent of the individual vorticity infinity norms.
The resulting class is the ORIGINAL specified spacetime vorticity. No
weak subsequence, limit norm bound, time-uniform weak limit or PDE limit
is supplied or asserted here. No private proof is ported.
-/

noncomputable section
namespace EulerLean.Euler.SpacetimeVorticityL2

open MeasureTheory Set Filter Metric CompactLabelTransport BoundedEulerTransport
open scoped ENNReal Topology NNReal

theorem lintegral_enorm_sq_eq {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    (f : A → E) (μ : Measure A) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (2 : ℝ≥0)) (by norm_num)).symm

/-- A genuine uniform section bound on a time measure of mass at most one.
The entire argument through Tonelli and the finite bound is in ENNReal. -/
theorem memLp_prod_two_and_norm_le {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] {μ : Measure A} {ν : Measure B} [SFinite ν]
    {F : A × B → E} (hF : AEStronglyMeasurable F (μ.prod ν))
    (hμ : μ univ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hsections : ∀ᵐ t ∂μ, MemLp (fun x => F (t, x)) 2 ν ∧
      (eLpNorm (fun x => F (t, x)) 2 ν).toReal ≤ C) :
    MemLp F 2 (μ.prod ν) ∧ (eLpNorm F 2 (μ.prod ν)).toReal ≤ C := by
  have hs : ∀ᵐ t ∂μ, (∫⁻ x, ‖F (t, x)‖ₑ ^ 2 ∂ν) ≤ ENNReal.ofReal C ^ 2 := by
    filter_upwards [hsections] with t ht
    rw [lintegral_enorm_sq_eq]
    apply ENNReal.pow_le_pow_left
    rw [← ENNReal.ofReal_toReal ht.1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal ht.2
  have hraw : (∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.prod ν) ≤ ENNReal.ofReal C ^ 2 := by
    calc
      _ = ∫⁻ t, ∫⁻ x, ‖F (t, x)‖ₑ ^ 2 ∂ν ∂μ :=
        lintegral_prod _ (hF.enorm.pow_const (2 : ℕ))
      _ ≤ ∫⁻ _t, ENNReal.ofReal C ^ 2 ∂μ := lintegral_mono_ae hs
      _ = ENNReal.ofReal C ^ 2 * μ univ := lintegral_const _
      _ ≤ ENNReal.ofReal C ^ 2 * 1 := mul_le_mul_right hμ _
      _ = _ := mul_one _
  have hnorm : eLpNorm F 2 (μ.prod ν) ≤ ENNReal.ofReal C := by
    rw [lintegral_enorm_sq_eq] at hraw
    exact (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hraw
  have hm : MemLp F 2 (μ.prod ν) := ⟨hF, hnorm.trans_lt ENNReal.ofReal_lt_top⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
  rw [ENNReal.toReal_ofReal hC] at ht
  exact ⟨hm, ht⟩

def bound (q M R : ℝ) : ℝ :=
  max M 0 * (volume (Metric.closedBall (0 : Plane) R)).toReal ^ ((1 / 2 : ℝ) - 1 / q)

theorem bound_nonneg (q M R : ℝ) : 0 ≤ bound q M R :=
  mul_nonneg (le_max_right M 0) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

section Construction
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
include h1 hTop hsupport hX

/-- Actual joint vorticity, actual per-time L2 membership, and its actual MP
invariance discharge every product-measure hypothesis. -/
theorem memLp_and_norm_le_initial :
    MemLp (Function.uncurry (vorticity w₀ R X)) 2 WeakEquation.spacetimeVolume ∧
      (eLpNorm (Function.uncurry (vorticity w₀ R X)) 2 WeakEquation.spacetimeVolume).toReal ≤
        (eLpNorm w₀ 2 volume).toReal := by
  have hm := vorticity_measurable h1 hTop hsupport hX
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hm ⊢
  apply memLp_prod_two_and_norm_le hm
    (by norm_num [Measure.restrict_apply_univ]) ENNReal.toReal_nonneg
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine ⟨memLp_vorticity h1 hTop hsupport hX 2 t (Ioo_subset_Icc_self ht), ?_⟩
  rw [norms h1 hTop hsupport hX 2 t (Ioo_subset_Icc_self ht)]

omit h1 hX in
/-- Common finite L1/Lq initial norms and the finite initial support give
the actual uniform initial L2 bound. -/
theorem initial_norm_two_le {q M : ℝ} (hq : 3 ≤ q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    (eLpNorm w₀ 2 volume).toReal ≤ bound q M R := by
  have hq0 : 0 ≤ q := by linarith
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (by linarith : (2 : ℝ) ≤ q)
  have hh := eLpNorm_toReal_le_of_ae_zero_outside Metric.isClosed_closedBall.measurableSet
    measure_closedBall_lt_top.ne (Eventually.of_forall hsupport)
    (initial_memLp hTop hsupport (ENNReal.ofReal q)) (by norm_num : (1 : ℝ≥0∞) ≤ 2) h2q ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq0] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hM).trans (le_max_left M 0))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))

theorem memLp_and_norm_bound {q M : ℝ} (hq : 3 ≤ q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    MemLp (Function.uncurry (vorticity w₀ R X)) 2 WeakEquation.spacetimeVolume ∧
      (eLpNorm (Function.uncurry (vorticity w₀ R X)) 2 WeakEquation.spacetimeVolume).toReal ≤ bound q M R := by
  have hm := memLp_and_norm_le_initial h1 hTop hsupport hX
  exact ⟨hm.1, hm.2.trans (initial_norm_two_le hTop hsupport hq hM)⟩

def spacetimeClass : Lp ℝ 2 WeakEquation.spacetimeVolume :=
  (memLp_and_norm_le_initial h1 hTop hsupport hX).1.toLp (Function.uncurry (vorticity w₀ R X))

theorem norm_spacetimeClass_le {q M : ℝ} (hq : 3 ≤ q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ‖spacetimeClass h1 hTop hsupport hX‖ ≤ bound q M R := by
  rw [spacetimeClass, Lp.norm_toLp]
  exact (memLp_and_norm_bound h1 hTop hsupport hX hq hM).2

end Construction
end EulerLean.Euler.SpacetimeVorticityL2
