import EulerLean.Euler.CanonicalBounds
import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Actual exterior-power estimates for canonical spatial Hölder continuity

The far-pole kernel difference is bounded by an inverse square. Its genuine
exterior L^{q′} norm, with q′>1, comes from an actual radial power integral.
Absolute integrability precedes the integral and seminorm formulas. These
leaves use the physical plane's standard volume and the unchanged kernel.
This module proves the exterior-power prerequisite and the actual singular
subtraction identity; it does not yet prove the whole-plane Hölder modulus.
No general-q Calderón–Zygmund or velocity-gradient estimate is asserted.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalHolder

open Set Filter MeasureTheory Measure
open scoped ENNReal Topology

/-- The exterior radial power integral is genuine for every exponent
below -2. The factor 2π is the actual angular measure of the physical plane. -/
theorem exterior_power_integral {a : ℝ} (ha : a < -2) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : Plane => ‖x‖ ^ a) {x | r < ‖x‖} volume ∧
      (∫ x : Plane in {x | r < ‖x‖}, ‖x‖ ^ a) =
        (2 * Real.pi / (-a - 2)) * r ^ (a + 2) := by
  let f : ℝ → ℝ := (Ioi r).indicator (fun t => t ^ a)
  have hf : Measurable f := (measurable_id.pow_const a).indicator measurableSet_Ioi
  have hradeq : (fun t : ℝ => t * f t) = (Ioi r).indicator (fun t => t ^ (a + 1)) := by
    funext t
    by_cases ht : r < t
    · simp only [f, indicator_of_mem (show t ∈ Ioi r from ht)]
      rw [Real.rpow_add (hr.trans ht), Real.rpow_one]
      ring
    · simp only [f, indicator_of_notMem (show t ∉ Ioi r from ht), mul_zero]
  have hrad : IntegrableOn (fun t : ℝ => t ^ (a + 1)) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hr
  have hi : Integrable (fun t : ℝ => t * f t) volume := by
    rw [hradeq]
    exact hrad.integrable_indicator measurableSet_Ioi
  have hplane : Integrable (fun x : Plane => f ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure Plane)).mpr
    simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using hi.integrableOn
  have hset : MeasurableSet {x : Plane | r < ‖x‖} := measurable_norm measurableSet_Ioi
  have heq : (fun x : Plane => f ‖x‖) = {x : Plane | r < ‖x‖}.indicator (fun x => ‖x‖ ^ a) := by
    funext x
    by_cases hx : r < ‖x‖ <;> simp only [f, indicator, mem_Ioi, mem_ofPred_eq, hx, ↓reduceIte]
  have hint : IntegrableOn (fun x : Plane => ‖x‖ ^ a) {x | r < ‖x‖} volume := by
    rw [heq] at hplane
    exact (integrable_indicator_iff hset).mp hplane
  refine ⟨hint, ?_⟩
  have hpolar := integral_radial_complex hf hplane
  rw [heq, integral_indicator hset, hradeq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (show Ioi r ⊆ Ioi (0 : ℝ) from fun _ ht => hr.trans ht)] at hpolar
  rw [hpolar, integral_Ioi_rpow_of_lt (by linarith : a + 1 < -1) hr]
  rw [show a + 1 + 1 = a + 2 by ring]
  have hden : a + 2 ≠ 0 := by linarith
  have hden' : -a - 2 ≠ 0 := by linarith
  field_simp
  ring

def inverseSquare (x : Plane) : ℝ := (‖x‖ ^ 2)⁻¹

theorem inverseSquare_nonneg (x : Plane) : 0 ≤ inverseSquare x := inv_nonneg.mpr (sq_nonneg _)

theorem norm_inverseSquare_rpow (s : ℝ) (x : Plane) :
    ‖inverseSquare x‖ ^ s = ‖x‖ ^ (-2 * s) := by
  rw [Real.norm_of_nonneg (inverseSquare_nonneg x)]
  unfold inverseSquare
  rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg _)]
  rw [← Real.rpow_neg (norm_nonneg _)]
  congr 1
  ring

theorem inverseSquare_exterior_integral {s : ℝ} (hs : 1 < s) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : Plane => ‖inverseSquare x‖ ^ s) {x | r < ‖x‖} volume ∧
      (∫ x : Plane in {x | r < ‖x‖}, ‖inverseSquare x‖ ^ s) =
        (Real.pi / (s - 1)) * r ^ (2 - 2 * s) := by
  simp_rw [norm_inverseSquare_rpow]
  have h := exterior_power_integral (by linarith : -2 * s < -2) hr
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show -2 * s + 2 = 2 - 2 * s by ring]
  have hden : s - 1 ≠ 0 := by linarith
  have hden' : -(-2 * s) - 2 ≠ 0 := by linarith
  field_simp

theorem memLp_inverseSquare_exterior {s : ℝ} (hs : 1 < s) {r : ℝ} (hr : 0 < r) :
    MemLp inverseSquare (ENNReal.ofReal s) ((volume : Measure Plane).restrict {x | r < ‖x‖}) := by
  apply (integrable_norm_rpow_iff
    ((measurable_norm.pow_const (2 : ℕ)).inv.aestronglyMeasurable.restrict)
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < s)).ne' ENNReal.ofReal_ne_top).mp
  simpa only [inverseSquare, IntegrableOn, Pi.inv_apply,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ s)] using
    (inverseSquare_exterior_integral hs hr).1

theorem norm_inverseSquare_exterior {s : ℝ} (hs : 1 < s) {r : ℝ} (hr : 0 < r) :
    (eLpNorm inverseSquare (ENNReal.ofReal s)
      ((volume : Measure Plane).restrict {x | r < ‖x‖})).toReal =
      (Real.pi / (s - 1)) ^ (1 / s) * r ^ (2 / s - 2) := by
  rw [eLpNorm_toReal_eq_integral_rpow (by linarith : 0 < s) (memLp_inverseSquare_exterior hs hr),
    (inverseSquare_exterior_integral hs hr).2,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  congr 2
  field_simp

theorem conjugateExponent_gt_one {q : ℝ} (hq : 2 < q) : 1 < Real.conjExponent q := by
  unfold Real.conjExponent
  apply (one_lt_div (by linarith : 0 < q - 1)).mpr
  linarith

def tailConstant (q : ℝ) : ℝ :=
  (Real.pi / (Real.conjExponent q - 1)) ^ (1 / Real.conjExponent q)

theorem tailConstant_pos {q : ℝ} (hq : 2 < q) : 0 < tailConstant q := by
  apply Real.rpow_pos_of_pos
  exact div_pos Real.pi_pos (sub_pos.mpr (conjugateExponent_gt_one hq))

/-- The exact far-pole constant and power at the conjugate exponent of the
actual q>2 vorticity. The constant depends only on q, before radius or pole. -/
theorem norm_inverseSquare_conjugate_exterior {q : ℝ} (hq : 2 < q)
    {r : ℝ} (hr : 0 < r) :
    MemLp inverseSquare (ENNReal.ofReal (Real.conjExponent q))
        ((volume : Measure Plane).restrict {x | r < ‖x‖}) ∧
      (eLpNorm inverseSquare (ENNReal.ofReal (Real.conjExponent q))
        ((volume : Measure Plane).restrict {x | r < ‖x‖})).toReal =
        tailConstant q * r ^ (-2 / q) := by
  refine ⟨memLp_inverseSquare_exterior (conjugateExponent_gt_one hq) hr, ?_⟩
  rw [norm_inverseSquare_exterior (conjugateExponent_gt_one hq) hr]
  have he : 2 / Real.conjExponent q - 2 = -2 / q := by
    have h := conjugateExponent_scaling hq
    rw [neg_div]
    linarith
  rw [he]
  rfl

theorem translated_inverseSquare_conjugate_exterior {q : ℝ} (hq : 2 < q)
    {r : ℝ} (hr : 0 < r) (x : Plane) :
    MemLp (fun y : Plane => inverseSquare (x - y)) (ENNReal.ofReal (Real.conjExponent q))
        ((volume : Measure Plane).restrict {y | r < ‖x - y‖}) ∧
      (eLpNorm (fun y : Plane => inverseSquare (x - y)) (ENNReal.ofReal (Real.conjExponent q))
        ((volume : Measure Plane).restrict {y | r < ‖x - y‖})).toReal =
        tailConstant q * r ^ (-2 / q) := by
  have hbase := norm_inverseSquare_conjugate_exterior hq hr
  have hm : MeasurePreserving (fun y : Plane => x - y)
      ((volume : Measure Plane).restrict {y | r < ‖x - y‖})
      ((volume : Measure Plane).restrict {y | r < ‖y‖}) :=
    ((volume : Measure Plane).measurePreserving_sub_left x).restrict_preimage
      (measurable_norm measurableSet_Ioi)
  refine ⟨hbase.1.comp_measurePreserving hm, ?_⟩
  have heq := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (Real.conjExponent q))
    hbase.1.aestronglyMeasurable hm
  exact (congrArg ENNReal.toReal heq).trans hbase.2

/-- Actual absolute convergence of both singular convolutions is supplied
by the real L1/Lq hypotheses before subtracting their integrals. -/
theorem canonical_difference_eq_integral {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hqω : MemLp ω (ENNReal.ofReal q) volume)
    (x x' : Plane) :
    Integrable (fun y : Plane => ω y • (kernel (x - y) - kernel (x' - y))) volume ∧
      canonicalVelocity ω x - canonicalVelocity ω x' =
        ∫ y : Plane, ω y • (kernel (x - y) - kernel (x' - y)) := by
  have hx := integrable_vorticity_smul_kernel_of_two_lt hq h1 hqω x
  have hx' := integrable_vorticity_smul_kernel_of_two_lt hq h1 hqω x'
  refine ⟨(hx.sub hx').congr (Eventually.of_forall fun y => (smul_sub _ _ _).symm), ?_⟩
  simpa only [canonicalVelocity, smul_sub] using (integral_sub hx hx').symm

end EulerLean.Euler.CanonicalHolder
