import EulerLean.Euler.CalderonZygmundWeakOneExtension
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Actual weak-(1,1)/L2 interpolation for the physical-gradient operator

The source is the already constructed REAL L2 physical-gradient operator.
High and low amplitudes are actual measurable indicators of the selected
L2 representative. Both pieces are in L2; for genuine Lp input with p>1
the high piece is genuinely L1. Actual L2 linearity then splits the output.

The quantitative distribution bound, joint measurable positive kernels,
Tonelli and the primary power layer-cake identity prove strong1<p<2 on
genuine L2 intersection Lp. The exact pth-power coefficient is
2*C*p/(p-1)+4*(8*pi)^2*p/(2-p). Finiteness precedes the output membership
and real norm estimates. For1<p<=3/2 the norm bound is at most a fixed
constant/(p-1), sufficient for linear large-q growth after duality.
No interpolation theorem, desired output membership or finite real output
norm is assumed. No rough physical derivative or general-q claim is made.
-/

noncomputable section
namespace EulerLean.Euler.WeakOneL2StrongLp
open Set Filter MeasureTheory RieszGradientL2
open scoped ENNReal Topology

def high (a : ℝ) (f : RealL2) : Plane → ℝ := {x | a < ‖f x‖}.indicator f
def low (a : ℝ) (f : RealL2) : Plane → ℝ := {x | ‖f x‖ ≤ a}.indicator f

theorem measurableSet_high (a : ℝ) (f : RealL2) : MeasurableSet {x : Plane | a < ‖f x‖} :=
  measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm

theorem measurableSet_low (a : ℝ) (f : RealL2) : MeasurableSet {x : Plane | ‖f x‖ ≤ a} :=
  measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const

theorem memLp_high (a : ℝ) (f : RealL2) : MemLp (high a f) 2 volume :=
  (Lp.memLp f).indicator (measurableSet_high a f)

theorem memLp_low (a : ℝ) (f : RealL2) : MemLp (low a f) 2 volume :=
  (Lp.memLp f).indicator (measurableSet_low a f)

theorem high_add_low (a : ℝ) (f : RealL2) (x : Plane) : high a f x + low a f x = f x := by
  by_cases hx : a < ‖f x‖
  · simp only [high, low, Set.indicator_apply, Set.mem_ofPred_eq,
      if_pos hx, if_neg (not_le.mpr hx), add_zero]
  · simp only [high, low, Set.indicator_apply, Set.mem_ofPred_eq,
      if_neg hx, if_pos (le_of_not_gt hx), zero_add]

theorem high_amplitude_power_bound {p a r : ℝ} (hp : 1 < p) (ha : 0 < a) (hr : a < r) :
    r ≤ a ^ (1 - p) * r ^ p := by
  have hr0 : 0 < r := ha.trans hr
  calc
    r = r ^ (1 - p) * r ^ p := by
      rw [← Real.rpow_add hr0, show 1 - p + p = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha hr.le (by linarith)) (Real.rpow_nonneg hr0.le _)

theorem integrable_high {p a : ℝ} (hp : 1 < p) (ha : 0 < a) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) : Integrable (high a f) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : Integrable (fun x : Plane => ‖f x‖ ^ p) volume := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (integrable_norm_rpow_iff hf.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mpr hf
  apply (hpow.const_mul (a ^ (1 - p))).mono' (memLp_high a f).aestronglyMeasurable
  filter_upwards [] with x
  by_cases hx : a < ‖f x‖
  · simpa only [high, Set.indicator_apply, Set.mem_ofPred_eq, if_pos hx] using high_amplitude_power_bound hp ha hx
  · simp only [high, Set.indicator_apply, Set.mem_ofPred_eq, if_neg hx, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem output_split (a : ℝ) (f : RealL2) :
    (operator f : Plane → Plane →L[ℝ] Plane) =ᵐ[volume]
      fun x => (applyFunction (memLp_high a f) : Plane → Plane →L[ℝ] Plane) x +
        (applyFunction (memLp_low a f) : Plane → Plane →L[ℝ] Plane) x := by
  have he : f = (memLp_high a f).toLp (high a f) + (memLp_low a f).toLp (low a f) := by
    apply Lp.ext
    filter_upwards [(memLp_high a f).coeFn_toLp, (memLp_low a f).coeFn_toLp,
      Lp.coeFn_add ((memLp_high a f).toLp (high a f)) ((memLp_low a f).toLp (low a f))] with x hh hl hs
    rw [hs, Pi.add_apply, hh, hl]
    exact (high_add_low a f x).symm
  have hmap : operator f = operator ((memLp_high a f).toLp (high a f)) +
      operator ((memLp_low a f).toLp (low a f)) := by
    simpa only [_root_.map_add] using congrArg (fun z : RealL2 => operator z) he
  have hae : (operator f : Plane → Plane →L[ℝ] Plane) =ᵐ[volume]
      (fun x => ((operator ((memLp_high a f).toLp (high a f)) +
        operator ((memLp_low a f).toLp (low a f))) : OperatorL2) x) :=
    Eventually.of_forall (fun x => congrArg (fun z : OperatorL2 => z x) hmap)
  filter_upwards [hae, Lp.coeFn_add (operator ((memLp_high a f).toLp (high a f)))
    (operator ((memLp_low a f).toLp (low a f)))] with x hx hAdd
  exact hx.trans hAdd

theorem distribution_bound {p a : ℝ} (hp : 1 < p) (ha : 0 < a) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) :
    volume {x : Plane | a < ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖} ≤
      ENNReal.ofReal ((2 * CalderonZygmundWeakOne.weakConstant / a) *
        (∫ x : Plane, ‖high a f x‖)) +
      ENNReal.ofReal ((4 * (8 * Real.pi) ^ 2 / a ^ 2) *
        (∫ x : Plane, ‖low a f x‖ ^ 2)) := by
  let H := applyFunction (memLp_high a f)
  let L := applyFunction (memLp_low a f)
  have hH := CalderonZygmundWeakOneExtension.weak_one_of_integrable
    (integrable_high hp ha f hf) (memLp_high a f) (half_pos ha)
  have hL2 := CalderonZygmundWeakOne.integral_norm_sq_operator_le (memLp_low a f)
  have hL := CalderonZygmundWeakOne.measure_norm_ge_le_sq hL2.1 (half_pos ha)
  have hH' : volume {x : Plane | a / 2 < ‖H x‖} ≤
      ENNReal.ofReal ((2 * CalderonZygmundWeakOne.weakConstant / a) * ∫ x : Plane, ‖high a f x‖) := by
    convert hH using 1
    congr 1
    field_simp
  have hL' : volume {x : Plane | a / 2 ≤ ‖L x‖} ≤
      ENNReal.ofReal ((4 * (8 * Real.pi) ^ 2 / a ^ 2) * ∫ x : Plane, ‖low a f x‖ ^ 2) := by
    apply hL.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((8 * Real.pi) ^ 2 * ∫ x : Plane, ‖low a f x‖ ^ 2) / (a / 2) ^ 2 :=
        div_le_div_of_nonneg_right hL2.2 (sq_nonneg _)
      _ = _ := by field_simp; ring
  have hsub : ∀ᵐ x : Plane ∂volume, a < ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ →
      x ∈ {x | a / 2 < ‖H x‖} ∪ {x | a / 2 ≤ ‖L x‖} := by
    filter_upwards [output_split a f] with x hx
    intro hax
    by_cases hh : a / 2 < ‖H x‖
    · exact Or.inl hh
    · right
      change a / 2 ≤ ‖L x‖
      have ht : ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ ≤ ‖H x‖ + ‖L x‖ := by
        rw [hx]
        exact norm_add_le _ _
      have hh' : ‖H x‖ ≤ a / 2 := le_of_not_gt hh
      linarith only [hax, ht, hh']
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add hH' hL'))

theorem lintegral_rpow_below {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    (∫⁻ a : ℝ in Ioo 0 r, ENNReal.ofReal (a ^ (p - 2))) =
      ENNReal.ofReal (r ^ (p - 1) / (p - 1)) := by
  have he : -1 < p - 2 := by linarith
  have hi : IntegrableOn (fun a : ℝ => a ^ (p - 2)) (Ioo 0 r) volume := by
    change Integrable _ (volume.restrict (Ioo 0 r))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) he).1
  have hn : ∀ᵐ a : ℝ ∂volume.restrict (Ioo 0 r), 0 ≤ a ^ (p - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact Real.rpow_nonneg ha.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl he)]
  congr 1
  rw [show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]

theorem lintegral_rpow_above {p r : ℝ} (hp : p < 2) (hr : 0 < r) :
    (∫⁻ a : ℝ in Ioi r, ENNReal.ofReal (a ^ (p - 3))) =
      ENNReal.ofReal (r ^ (p - 2) / (2 - p)) := by
  have he : p - 3 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt he hr
  have hn : ∀ᵐ a : ℝ ∂volume.restrict (Ioi r), 0 ≤ a ^ (p - 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact Real.rpow_nonneg (hr.trans ha).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_rpow_of_lt he hr]
  congr 1
  rw [show p - 3 + 1 = p - 2 by ring]
  rw [show 2 - p = -(p - 2) by ring, div_neg, neg_div]

def highPowerKernel (p r a : ℝ) : ℝ≥0∞ :=
  if a < r then ENNReal.ofReal (r * a ^ (p - 2)) else 0

def lowPowerKernel (p r a : ℝ) : ℝ≥0∞ :=
  if r ≤ a then ENNReal.ofReal (r ^ 2 * a ^ (p - 3)) else 0

theorem lintegral_highPowerKernel {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    (∫⁻ a : ℝ in Ioi 0, highPowerKernel p r a) = ENNReal.ofReal (r ^ p / (p - 1)) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp [highPowerKernel, Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hk : highPowerKernel p r = (Iio r).indicator
        (fun a => ENNReal.ofReal r * ENNReal.ofReal (a ^ (p - 2))) := by
      funext a
      simp only [highPowerKernel, Set.indicator_apply, mem_Iio]
      split_ifs <;> simp only [ENNReal.ofReal_mul hr.le]
    rw [hk, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio r) (Ioi 0), Ioi_inter_Iio,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rpow_below hp hr,
      ← ENNReal.ofReal_mul hr.le]
    congr 1
    have hpow : r * r ^ (p - 1) = r ^ p := by
      calc
        _ = r ^ (1 : ℝ) * r ^ (p - 1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
    rw [← mul_div_assoc, hpow]

theorem lintegral_lowPowerKernel {p r : ℝ} (hp : 1 < p) (hp2 : p < 2) (hr : 0 ≤ r) :
    (∫⁻ a : ℝ in Ioi 0, lowPowerKernel p r a) = ENNReal.ofReal (r ^ p / (2 - p)) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp [lowPowerKernel, Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hk : lowPowerKernel p r = (Ici r).indicator
        (fun a => ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (a ^ (p - 3))) := by
      funext a
      simp only [lowPowerKernel, Set.indicator_apply, mem_Ici]
      split_ifs <;> simp only [ENNReal.ofReal_mul (sq_nonneg r)]
    have hi : Ici r ∩ Ioi (0 : ℝ) = Ici r :=
      inter_eq_left.mpr (fun _ ha => hr.trans_le ha)
    rw [hk, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hi, ← restrict_Ioi_eq_restrict_Ici,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rpow_above hp2 hr,
      ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have hpow : r ^ 2 * r ^ (p - 2) = r ^ p := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      congr 1
      norm_num
    rw [← mul_div_assoc, hpow]

theorem measurable_powerKernels (p : ℝ) (f : RealL2) :
    Measurable (fun z : ℝ × Plane => highPowerKernel p ‖f z.2‖ z.1) ∧
      Measurable (fun z : ℝ × Plane => lowPowerKernel p ‖f z.2‖ z.1) := by
  have hf : Measurable (f : Plane → ℝ) := (Lp.stronglyMeasurable f).measurable
  constructor
  · apply Measurable.ite (measurableSet_lt measurable_fst (hf.comp measurable_snd).norm)
    · fun_prop
    · exact measurable_const
  · apply Measurable.ite (measurableSet_le (hf.comp measurable_snd).norm measurable_fst)
    · fun_prop
    · exact measurable_const

theorem integrated_powerKernels {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (f : RealL2) :
    (∫⁻ a : ℝ in Ioi 0, ∫⁻ x : Plane, highPowerKernel p ‖f x‖ a) =
        (ENNReal.ofReal (p - 1))⁻¹ * ∫⁻ x : Plane, ENNReal.ofReal (‖f x‖ ^ p) ∧
      (∫⁻ a : ℝ in Ioi 0, ∫⁻ x : Plane, lowPowerKernel p ‖f x‖ a) =
        (ENNReal.ofReal (2 - p))⁻¹ * ∫⁻ x : Plane, ENNReal.ofReal (‖f x‖ ^ p) := by
  have hm := measurable_powerKernels p f
  constructor
  · rw [lintegral_lintegral_swap hm.1.aemeasurable]
    simp_rw [lintegral_highPowerKernel hp (norm_nonneg _),
      ENNReal.ofReal_div_of_pos (by linarith : 0 < p - 1), div_eq_mul_inv, mul_comm _ (ENNReal.ofReal (p - 1))⁻¹]
    exact lintegral_const_mul' _ _ (by simpa using hp)
  · rw [lintegral_lintegral_swap hm.2.aemeasurable]
    simp_rw [lintegral_lowPowerKernel hp hp2 (norm_nonneg _),
      ENNReal.ofReal_div_of_pos (by linarith : 0 < 2 - p), div_eq_mul_inv, mul_comm _ (ENNReal.ofReal (2 - p))⁻¹]
    exact lintegral_const_mul' _ _ (by simpa using hp2)

theorem powerKernel_sections {p a : ℝ} (hp : 1 < p) (ha : 0 < a) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) :
    (∫⁻ x : Plane, highPowerKernel p ‖f x‖ a) =
        ENNReal.ofReal (a ^ (p - 2) * ∫ x : Plane, ‖high a f x‖) ∧
      (∫⁻ x : Plane, lowPowerKernel p ‖f x‖ a) =
        ENNReal.ofReal (a ^ (p - 3) * ∫ x : Plane, ‖low a f x‖ ^ 2) := by
  have hH := (integrable_high hp ha f hf).norm.mul_const (a ^ (p - 2))
  have hL := (memLp_two_iff_integrable_sq_norm (memLp_low a f).aestronglyMeasurable).mp
    (memLp_low a f)
  constructor
  · have he (x : Plane) : highPowerKernel p ‖f x‖ a =
        ENNReal.ofReal (‖high a f x‖ * a ^ (p - 2)) := by
      by_cases hx : a < ‖f x‖ <;>
        simp only [highPowerKernel, high, Set.indicator_apply, Set.mem_ofPred_eq,
          hx, if_true, if_false, norm_zero, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr he, ← ofReal_integral_eq_lintegral_ofReal hH
      (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ha.le _)),
      integral_mul_const, mul_comm]
  · have he (x : Plane) : lowPowerKernel p ‖f x‖ a =
        ENNReal.ofReal (‖low a f x‖ ^ 2 * a ^ (p - 3)) := by
      by_cases hx : ‖f x‖ ≤ a <;>
        simp only [lowPowerKernel, low, Set.indicator_apply, Set.mem_ofPred_eq,
          hx, if_true, if_false, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul,
          ENNReal.ofReal_zero]
    rw [lintegral_congr he, ← ofReal_integral_eq_lintegral_ofReal (hL.mul_const _)
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ha.le _)),
      integral_mul_const, mul_comm]

theorem weighted_distribution_bound {p a : ℝ} (hp : 1 < p) (ha : 0 < a) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) :
    volume {x : Plane | a < ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖} * ENNReal.ofReal (a ^ (p - 1)) ≤
      ENNReal.ofReal (2 * CalderonZygmundWeakOne.weakConstant) *
        (∫⁻ x : Plane, highPowerKernel p ‖f x‖ a) +
      ENNReal.ofReal (4 * (8 * Real.pi) ^ 2) *
        (∫⁻ x : Plane, lowPowerKernel p ‖f x‖ a) := by
  have hC := CalderonZygmundWeakOne.weakConstant_pos.le
  have hmassH : 0 ≤ ∫ x : Plane, ‖high a f x‖ := integral_nonneg fun _ => norm_nonneg _
  have hmassL : 0 ≤ ∫ x : Plane, ‖low a f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hA : 0 ≤ (2 * CalderonZygmundWeakOne.weakConstant / a) * ∫ x : Plane, ‖high a f x‖ := by positivity
  have hB : 0 ≤ (4 * (8 * Real.pi) ^ 2 / a ^ 2) * ∫ x : Plane, ‖low a f x‖ ^ 2 := by positivity
  have hpow1 : a ^ (p - 1) = a * a ^ (p - 2) := by
    calc
      _ = a ^ (1 + (p - 2)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add ha, Real.rpow_one]
  have hpow2 : a ^ (p - 1) = a ^ 2 * a ^ (p - 3) := by
    calc
      _ = a ^ ((2 : ℕ) + (p - 3)) := by congr 1; norm_num; ring
      _ = _ := by rw [Real.rpow_add ha, Real.rpow_natCast]
  apply (mul_le_mul' (distribution_bound hp ha f hf) (le_refl (ENNReal.ofReal (a ^ (p - 1))))).trans_eq
  rw [add_mul, (powerKernel_sections hp ha f hf).1, (powerKernel_sections hp ha f hf).2]
  congr 1
  · rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * CalderonZygmundWeakOne.weakConstant)]
    congr 1
    rw [hpow1]
    field_simp [ha.ne']
  · rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (8 * Real.pi) ^ 2)]
    congr 1
    rw [hpow2]
    field_simp [ha.ne']

def interpolationConstant (p : ℝ) : ℝ :=
  2 * CalderonZygmundWeakOne.weakConstant * p / (p - 1) +
    4 * (8 * Real.pi) ^ 2 * p / (2 - p)

theorem lintegral_output_rpow_le {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) :
    (∫⁻ x : Plane, ENNReal.ofReal (‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ ^ p)) ≤
      ENNReal.ofReal (interpolationConstant p) * ∫⁻ x : Plane, ENNReal.ofReal (‖f x‖ ^ p) := by
  have hC := CalderonZygmundWeakOne.weakConstant_pos.le
  have hm := measurable_powerKernels p f
  have hH : Measurable (fun a : ℝ => ∫⁻ x : Plane, highPowerKernel p ‖f x‖ a) :=
    hm.1.lintegral_prod_right
  have hL : Measurable (fun a : ℝ => ∫⁻ x : Plane, lowPowerKernel p ‖f x‖ a) :=
    hm.2.lintegral_prod_right
  calc
    _ = ENNReal.ofReal p * ∫⁻ a : ℝ in Ioi 0,
        volume {x : Plane | a < ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖} *
          ENNReal.ofReal (a ^ (p - 1)) :=
      lintegral_rpow_eq_lintegral_meas_lt_mul volume (Eventually.of_forall fun _ => norm_nonneg _)
        (Lp.stronglyMeasurable (operator f)).measurable.norm.aemeasurable (zero_lt_one.trans hp)
    _ ≤ ENNReal.ofReal p * ∫⁻ a : ℝ in Ioi 0,
        (ENNReal.ofReal (2 * CalderonZygmundWeakOne.weakConstant) *
          (∫⁻ x : Plane, highPowerKernel p ‖f x‖ a) +
        ENNReal.ofReal (4 * (8 * Real.pi) ^ 2) * (∫⁻ x : Plane, lowPowerKernel p ‖f x‖ a)) := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact weighted_distribution_bound hp ha f hf
    _ = ENNReal.ofReal p *
        (ENNReal.ofReal (2 * CalderonZygmundWeakOne.weakConstant) *
          (∫⁻ a : ℝ in Ioi 0, ∫⁻ x : Plane, highPowerKernel p ‖f x‖ a) +
        ENNReal.ofReal (4 * (8 * Real.pi) ^ 2) *
          (∫⁻ a : ℝ in Ioi 0, ∫⁻ x : Plane, lowPowerKernel p ‖f x‖ a)) := by
      have hmH : Measurable (fun a : ℝ => ENNReal.ofReal (2 * CalderonZygmundWeakOne.weakConstant) *
          (∫⁻ x : Plane, highPowerKernel p ‖f x‖ a)) := measurable_const.mul hH
      rw [lintegral_add_left hmH,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
      rw [(integrated_powerKernels hp hp2 f).1, (integrated_powerKernels hp hp2 f).2]
      have h1 : 0 ≤ 2 * CalderonZygmundWeakOne.weakConstant * p / (p - 1) := by positivity
      have h2 : 0 ≤ 4 * (8 * Real.pi) ^ 2 * p / (2 - p) := by positivity
      change _ = ENNReal.ofReal
        (2 * CalderonZygmundWeakOne.weakConstant * p / (p - 1) +
          4 * (8 * Real.pi) ^ 2 * p / (2 - p)) * _
      rw [ENNReal.ofReal_add h1 h2,
        ENNReal.ofReal_div_of_pos (by linarith : 0 < p - 1),
        ENNReal.ofReal_div_of_pos (by linarith : 0 < 2 - p),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * CalderonZygmundWeakOne.weakConstant),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (8 * Real.pi) ^ 2)]
      simp only [div_eq_mul_inv]
      ring

theorem interpolationConstant_nonneg {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    0 ≤ interpolationConstant p := by
  have hC := CalderonZygmundWeakOne.weakConstant_pos.le
  unfold interpolationConstant
  positivity

theorem strong_p_class {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) :
    MemLp (operator f : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume ∧
      (∫ x : Plane, ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ ^ p) ≤
        interpolationConstant p * ∫ x : Plane, ‖f x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hIn : Integrable (fun x : Plane => ‖f x‖ ^ p) volume := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (integrable_norm_rpow_iff hf.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mpr hf
  have hnIn : ∀ᵐ x : Plane ∂volume, 0 ≤ ‖f x‖ ^ p :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hnOut : ∀ᵐ x : Plane ∂volume, 0 ≤ ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ ^ p :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hb := lintegral_output_rpow_le hp hp2 f hf
  rw [← ofReal_integral_eq_lintegral_ofReal hIn hnIn] at hb
  have hfinite : (∫⁻ x : Plane, ENNReal.ofReal (‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ ^ p)) < ⊤ :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have ht : Measurable (operator f : Plane → Plane →L[ℝ] Plane) :=
    (Lp.stronglyMeasurable (operator f)).measurable
  have hOut : Integrable (fun x : Plane => ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ ^ p) volume := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal hnOut).mpr hfinite⟩
    exact (by fun_prop : Measurable (fun x : Plane => ‖(operator f : Plane → Plane →L[ℝ] Plane) x‖ ^ p)).aestronglyMeasurable
  have hmem : MemLp (operator f : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume := by
    apply (integrable_norm_rpow_iff (Lp.memLp (operator f)).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp0.le] using hOut
  refine ⟨hmem, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hOut hnOut,
    ← ENNReal.ofReal_mul (interpolationConstant_nonneg hp hp2)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (interpolationConstant_nonneg hp hp2)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _))).mp hb

theorem norm_bound_class {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) :
    MemLp (operator f : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume ∧
      (eLpNorm (operator f : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume).toReal ≤
        (interpolationConstant p) ^ (1 / p) * (eLpNorm (f : Plane → ℝ) (ENNReal.ofReal p) volume).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hh := strong_p_class hp hp2 f hf
  refine ⟨hh.1, ?_⟩
  rw [eLpNorm_toReal_eq_integral_rpow hp0 hh.1, eLpNorm_toReal_eq_integral_rpow hp0 hf]
  calc
    _ ≤ (interpolationConstant p * ∫ x : Plane, ‖f x‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hh.2
        (by positivity)
    _ = _ := Real.mul_rpow (interpolationConstant_nonneg hp hp2)
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)

def nearOneConstant : ℝ :=
  1 + 3 * CalderonZygmundWeakOne.weakConstant + 6 * (8 * Real.pi) ^ 2

theorem interpolationConstant_le_near_one {p : ℝ} (hp : 1 < p) (hp3 : p ≤ 3 / 2) :
    interpolationConstant p ≤ nearOneConstant / (p - 1) := by
  have hC := CalderonZygmundWeakOne.weakConstant_pos.le
  have hd : 0 < p - 1 := by linarith
  have hd2 : 0 < 2 - p := by linarith
  have hFirst : 2 * CalderonZygmundWeakOne.weakConstant * p / (p - 1) ≤
      3 * CalderonZygmundWeakOne.weakConstant / (p - 1) := by
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith
  have hSecond : 4 * (8 * Real.pi) ^ 2 * p / (2 - p) ≤ 12 * (8 * Real.pi) ^ 2 := by
    apply (div_le_iff₀ hd2).mpr
    nlinarith [sq_nonneg (8 * Real.pi)]
  have hThird : 12 * (8 * Real.pi) ^ 2 ≤ 6 * (8 * Real.pi) ^ 2 / (p - 1) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (8 * Real.pi)]
  unfold interpolationConstant nearOneConstant
  calc
    _ ≤ 3 * CalderonZygmundWeakOne.weakConstant / (p - 1) + 6 * (8 * Real.pi) ^ 2 / (p - 1) :=
      add_le_add hFirst (hSecond.trans hThird)
    _ ≤ _ := by rw [← add_div]; apply div_le_div_of_nonneg_right _ hd.le; linarith

theorem near_one_norm_bound_class {p : ℝ} (hp : 1 < p) (hp3 : p ≤ 3 / 2) (f : RealL2)
    (hf : MemLp (f : Plane → ℝ) (ENNReal.ofReal p) volume) :
    MemLp (operator f : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume ∧
      (eLpNorm (operator f : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume).toReal ≤
        (nearOneConstant / (p - 1)) * (eLpNorm (f : Plane → ℝ) (ENNReal.ofReal p) volume).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp2 : p < 2 := by linarith
  have hh := norm_bound_class hp hp2 f hf
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  have hC := CalderonZygmundWeakOne.weakConstant_pos.le
  have hK : 1 ≤ nearOneConstant / (p - 1) := by
    apply (le_div_iff₀ (by linarith : 0 < p - 1)).mpr
    unfold nearOneConstant
    nlinarith [sq_nonneg (8 * Real.pi)]
  exact (Real.rpow_le_rpow (interpolationConstant_nonneg hp hp2)
    (interpolationConstant_le_near_one hp hp3) (by positivity : 0 ≤ 1 / p)).trans
      (Real.rpow_le_self_of_one_le hK ((div_le_one hp0).mpr hp.le))

theorem strong_p {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume ∧
      (∫ x : Plane, ‖(applyFunction hf2 : Plane → Plane →L[ℝ] Plane) x‖ ^ p) ≤
        interpolationConstant p * ∫ x : Plane, ‖f x‖ ^ p := by
  have hF : MemLp (hf2.toLp f : Plane → ℝ) (ENNReal.ofReal p) volume :=
    hf.ae_eq hf2.coeFn_toLp.symm
  have hh := strong_p_class hp hp2 (hf2.toLp f) hF
  have he : (∫ x : Plane, ‖hf2.toLp f x‖ ^ p) = ∫ x : Plane, ‖f x‖ ^ p :=
    integral_congr_ae (hf2.coeFn_toLp.fun_comp (fun r : ℝ => ‖r‖ ^ p))
  rw [he] at hh
  exact hh

theorem norm_bound {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume ∧
      (eLpNorm (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume).toReal ≤
        (interpolationConstant p) ^ (1 / p) * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hF : MemLp (hf2.toLp f : Plane → ℝ) (ENNReal.ofReal p) volume :=
    hf.ae_eq hf2.coeFn_toLp.symm
  have hh := norm_bound_class hp hp2 (hf2.toLp f) hF
  rw [eLpNorm_congr_ae hf2.coeFn_toLp] at hh
  exact hh

theorem near_one_norm_bound {p : ℝ} (hp : 1 < p) (hp3 : p ≤ 3 / 2) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume ∧
      (eLpNorm (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal p) volume).toReal ≤
        (nearOneConstant / (p - 1)) * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hF : MemLp (hf2.toLp f : Plane → ℝ) (ENNReal.ofReal p) volume :=
    hf.ae_eq hf2.coeFn_toLp.symm
  have hh := near_one_norm_bound_class hp hp3 (hf2.toLp f) hF
  rw [eLpNorm_congr_ae hf2.coeFn_toLp] at hh
  exact hh

end EulerLean.Euler.WeakOneL2StrongLp
