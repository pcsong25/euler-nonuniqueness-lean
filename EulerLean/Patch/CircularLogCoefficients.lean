import EulerLean.Patch.CircularLogAbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Elab.Tactic.Omega

/-!
# The actual nonzero Fourier coefficients of the circular logarithm

Source: PDF page83, immediately below (7.15). The actual kernel
`CircularLogFourier.L0 theta = log|exp(I*theta)-1|` has mean zero and
nonzero coefficients -1/(2|m|), with probability Haar measure on the
circle of period 2*pi. The final angular formula displays the manuscript's
normalization 1/(2*pi) explicitly.

For 0 <= r < 1 the genuine Taylor series of the complex logarithm gives
an actual Fourier series. Geometric bounds prove the absolute integrability
needed before summing its tested integrals. Character orthogonality then
computes each coefficient. The previously proved genuine L1 Abel boundary
limit passes these computed values to r=1. No coefficient formula,
contour linearization or contour evolution is assumed.
-/

noncomputable section
namespace EulerLean.Patch.CircularLogCoefficients
open Set Filter MeasureTheory Complex CircularLogFourier
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)

def coeff (r : ℝ) (n : ℕ) : ℂ := -((r ^ (n + 1) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)
def term (r : ℝ) (n : ℕ) (x : 𝕋) : ℂ :=
  coeff r n * (fourier ((n : ℤ) + 1) x + fourier (-((n : ℤ) + 1)) x)

theorem fourier_pow_nat (j : ℤ) (n : ℕ) (x : 𝕋) :
    (fourier j x) ^ n = fourier ((n : ℤ) * j) x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, fourier_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← fourier_add]
    congr 2
    push_cast
    ring_nf

theorem kernel_eq_log_re (r : ℝ) (x : 𝕋) :
    CircularLogFourier.kernel (r : ℂ) x =
      ((Complex.log (1 - (r : ℂ) * fourier (-1) x)).re : ℂ) := by
  have hunit : ‖fourier 1 x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hprod : fourier 1 x * fourier (-1) x = 1 := by rw [← fourier_add]; norm_num
  have he : fourier 1 x * (1 - (r : ℂ) * fourier (-1) x) = fourier 1 x - (r : ℂ) := by
    calc
      _ = fourier 1 x - (r : ℂ) * (fourier 1 x * fourier (-1) x) := by ring
      _ = _ := by rw [hprod, mul_one]
  have hn := congrArg norm he
  rw [norm_mul, hunit, one_mul] at hn
  simp only [CircularLogFourier.kernel, Complex.log_re, hn]

theorem real_character (j : ℤ) (x : 𝕋) :
    ((fourier (-j) x).re : ℂ) = (fourier j x + fourier (-j) x) / 2 := by
  rw [fourier_neg, Complex.conj_re, Complex.add_conj]
  push_cast
  ring

theorem taylor_term (r : ℝ) (n : ℕ) (x : 𝕋) :
    -Complex.ofRealCLM (Complex.reCLM (((r : ℂ) * fourier (-1) x) ^ (n + 1) / (n + 1))) =
      term r n x := by
  have hq : ((r : ℂ) * fourier (-1) x) ^ (n + 1) / (n + 1) =
      ((r ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) * fourier (-((n : ℤ) + 1)) x := by
    rw [mul_pow, fourier_pow_nat]
    push_cast
    ring_nf
  rw [hq]
  simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.ofReal_mul, real_character]
  unfold term coeff
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
  field_simp [hn]

theorem hasSum_term {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (x : 𝕋) :
    HasSum (fun n : ℕ => term r n x) (CircularLogFourier.kernel (r : ℂ) x) := by
  have hz : ‖(r : ℂ) * fourier (-1) x‖ < 1 := by
    rw [norm_mul, show ‖fourier (-1) x‖ = 1 by rw [fourier_apply, Circle.norm_coe],
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  have hs := ((Complex.ofRealCLM.comp Complex.reCLM).hasSum
    (Complex.hasSum_taylorSeries_neg_log' hz)).neg
  have he : -(Complex.ofRealCLM.comp Complex.reCLM)
      (-Complex.log (1 - (r : ℂ) * fourier (-1) x)) = CircularLogFourier.kernel (r : ℂ) x := by
    simp only [ContinuousLinearMap.comp_apply, map_neg, neg_neg,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, kernel_eq_log_re]
  rw [he] at hs
  exact hs.congr_fun (fun n => (taylor_term r n x).symm)

theorem norm_coeff {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖coeff r n‖ = r ^ (n + 1) / (2 * ((n : ℝ) + 1)) := by
  rw [coeff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (pow_nonneg hr _) (by positivity))]

theorem norm_term_le {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (n : ℕ) (x : 𝕋) :
    ‖term r n x‖ ≤ r ^ n := by
  have hr0 : 0 ≤ r := hr.1
  have hunit (j : ℤ) : ‖fourier j x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hb : ‖fourier ((n : ℤ) + 1) x + fourier (-((n : ℤ) + 1)) x‖ ≤ 2 := by
    have hh := norm_add_le (fourier ((n : ℤ) + 1) x) (fourier (-((n : ℤ) + 1)) x)
    rw [hunit, hunit] at hh
    linarith only [hh]
  rw [term, norm_mul, norm_coeff hr.1]
  calc
    _ ≤ (r ^ (n + 1) / (2 * ((n : ℝ) + 1))) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = r ^ (n + 1) / ((n : ℝ) + 1) := by field_simp
    _ ≤ r ^ (n + 1) := div_le_self (pow_nonneg hr.1 _)
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
    _ ≤ r ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.1 _) hr.2.le

theorem integrable_term {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    Integrable (term r n) Haar := by
  have hc : Continuous (term r n) := by unfold term; fun_prop
  exact (integrable_const (r ^ n)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (norm_term_le hr n))

theorem integrable_fourier (j : ℤ) : Integrable (fourier j : 𝕋 → ℂ) Haar := by
  simpa only [smul_eq_mul, mul_one] using
    (integrable_const (1 : ℂ) : Integrable (fun _ : 𝕋 => (1 : ℂ)) Haar).fourier_smul j

theorem fourierCoeff_term (r : ℝ) (n : ℕ) (m : ℤ) :
    fourierCoeff (term r n) m = coeff r n *
      ((Pi.single ((n : ℤ) + 1) (1 : ℂ) : ℤ → ℂ) m +
        (Pi.single (-((n : ℤ) + 1)) (1 : ℂ) : ℤ → ℂ) m) := by
  change fourierCoeff (fun x => coeff r n *
    (fourier ((n : ℤ) + 1) x + fourier (-((n : ℤ) + 1)) x)) m = _
  rw [fourierCoeff.const_mul]
  have hh := congrFun (fourierCoeff.add (integrable_fourier ((n : ℤ) + 1))
    (integrable_fourier (-((n : ℤ) + 1)))) m
  change fourierCoeff (fun x => fourier ((n : ℤ) + 1) x + fourier (-((n : ℤ) + 1)) x) m = _ at hh
  rw [hh]
  simp only [Pi.add_apply, fourierCoeff_fourier]

theorem hasSum_fourierCoeff {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (m : ℤ) :
    HasSum (fun n : ℕ => fourierCoeff (term r n) m)
      (fourierCoeff (CircularLogFourier.kernel (r : ℂ)) m) := by
  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_abs_lt_one (by simpa only [abs_of_nonneg hr.1] using hr.2)
  have hm (n : ℕ) : AEStronglyMeasurable (fun x : 𝕋 => fourier (-m) x • term r n x) Haar :=
    ((integrable_term hr n).fourier_smul (-m)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂Haar, ‖fourier (-m) x • term r n x‖ ≤ r ^ n := by
    filter_upwards [] with x
    rw [norm_smul, show ‖fourier (-m) x‖ = 1 by rw [fourier_apply, Circle.norm_coe], one_mul]
    exact norm_term_le hr n x
  have hs := hasSum_integral_of_dominated_convergence (fun n (_ : 𝕋) => r ^ n) hm hb
    (Eventually.of_forall (fun _ => hgeom)) (integrable_const _)
    (Eventually.of_forall (fun x => (hasSum_term hr x).const_smul (fourier (-m) x)))
  simpa only [fourierCoeff] using hs

theorem coefficient_positive {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    fourierCoeff (CircularLogFourier.kernel (r : ℂ)) ((k : ℤ) + 1) = coeff r k := by
  classical
  have hz (n : ℕ) (hn : n ≠ k) : fourierCoeff (term r n) ((k : ℤ) + 1) = 0 := by
    rw [fourierCoeff_term]
    have hpos : (k : ℤ) + 1 ≠ (n : ℤ) + 1 := by omega
    have hneg : (k : ℤ) + 1 ≠ -((n : ℤ) + 1) := by omega
    rw [Pi.single_eq_of_ne hpos, Pi.single_eq_of_ne hneg, zero_add, mul_zero]
  have hh := (hasSum_fourierCoeff hr ((k : ℤ) + 1)).unique (hasSum_single k hz)
  rw [fourierCoeff_term] at hh
  have hneg : (k : ℤ) + 1 ≠ -((k : ℤ) + 1) := by omega
  simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hneg, add_zero, mul_one] using hh

theorem coefficient_negative {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    fourierCoeff (CircularLogFourier.kernel (r : ℂ)) (-((k : ℤ) + 1)) = coeff r k := by
  classical
  have hz (n : ℕ) (hn : n ≠ k) : fourierCoeff (term r n) (-((k : ℤ) + 1)) = 0 := by
    rw [fourierCoeff_term]
    have hpos : -((k : ℤ) + 1) ≠ (n : ℤ) + 1 := by omega
    have hneg : -((k : ℤ) + 1) ≠ -((n : ℤ) + 1) := by omega
    rw [Pi.single_eq_of_ne hpos, Pi.single_eq_of_ne hneg, zero_add, mul_zero]
  have hh := (hasSum_fourierCoeff hr (-((k : ℤ) + 1))).unique (hasSum_single k hz)
  rw [fourierCoeff_term] at hh
  have hpos : -((k : ℤ) + 1) ≠ (k : ℤ) + 1 := by omega
  simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hpos, zero_add, mul_one] using hh


def abelRadius (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)

theorem abelRadius_range (n : ℕ) : abelRadius n ∈ Ico (0 : ℝ) 1 := by
  have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> unfold abelRadius <;> linarith

theorem tendsto_abelRadius : Tendsto abelRadius atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
    (hp.mul_const (1 / 2 : ℝ))
  change Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 1)
  simpa only [pow_succ, zero_mul, sub_zero] using hh

theorem tendsto_coeff (k : ℕ) :
    Tendsto (fun n => coeff (abelRadius n) k) atTop (𝓝 (coeff 1 k)) := by
  unfold coeff
  exact ((tendsto_abelRadius.pow (k + 1)).div_const (2 * ((k : ℝ) + 1))).ofReal.neg

theorem boundary_coefficient_positive (k : ℕ) :
    fourierCoeff (CircularLogFourier.kernel 1) ((k : ℤ) + 1) = coeff 1 k := by
  have hh := CircularLogAbelLimit.tendsto_fourierCoeff
    (fun n => ⟨(abelRadius_range n).1, (abelRadius_range n).2.le⟩) tendsto_abelRadius ((k : ℤ) + 1)
  simp only [coefficient_positive (abelRadius_range _)] at hh
  exact tendsto_nhds_unique hh (tendsto_coeff k)

theorem boundary_coefficient_negative (k : ℕ) :
    fourierCoeff (CircularLogFourier.kernel 1) (-((k : ℤ) + 1)) = coeff 1 k := by
  have hh := CircularLogAbelLimit.tendsto_fourierCoeff
    (fun n => ⟨(abelRadius_range n).1, (abelRadius_range n).2.le⟩) tendsto_abelRadius (-((k : ℤ) + 1))
  simp only [coefficient_negative (abelRadius_range _)] at hh
  exact tendsto_nhds_unique hh (tendsto_coeff k)

theorem boundary_coefficient_nonzero (m : ℤ) (hm : m ≠ 0) :
    fourierCoeff (CircularLogFourier.kernel 1) m = -((1 / (2 * |(m : ℝ)|) : ℝ) : ℂ) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact (hm rfl).elim
    | succ n =>
      have hh := boundary_coefficient_positive n
      simpa only [coeff, one_pow, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one,
        Int.cast_add, Int.cast_one, Int.cast_natCast, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)] using hh
  | negSucc n =>
    have hh := boundary_coefficient_negative n
    simpa only [coeff, one_pow, Int.negSucc_eq, Int.cast_neg, Nat.cast_add, Nat.cast_one, Int.cast_add,
      Int.cast_natCast, Int.cast_one, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)] using hh

theorem boundary_coefficient (m : ℤ) :
    fourierCoeff (CircularLogFourier.kernel 1) m =
      if m = 0 then 0 else -((1 / (2 * |(m : ℝ)|) : ℝ) : ℂ) := by
  split_ifs with hm
  · subst m
    exact CircularLogFourier.fourierCoeff_L0_zero
  · exact boundary_coefficient_nonzero m hm

/-- The literal source Fourier integral, with the source angular normalization. -/
theorem normalized_L0_coefficient (m : ℤ) :
    (1 / (2 * Real.pi) : ℝ) •
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (-Complex.I * m * θ) * (CircularLogFourier.L0 θ : ℂ)) =
      if m = 0 then 0 else -((1 / (2 * |(m : ℝ)|) : ℝ) : ℂ) := by
  unfold CircularLogFourier.L0
  rw [← CircularLogFourier.coefficient_eq_angular]
  exact boundary_coefficient m

end EulerLean.Patch.CircularLogCoefficients
