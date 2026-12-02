import EulerLean.Patch.CircularLogFourier
import EulerLean.Euler.RegularFlowStrongTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A genuine L1 Abel boundary limit for the circular logarithm

The actual shifted kernel log|exp(I*theta)-r| converges in L1 on the
probability circle to the literal boundary kernel as r tends to1 inside
[0,1]. The nonnegative defects log2-kernel all have the SAME integral,
by the proved actual zero means. The genuine Scheffe argument applies to
these integrable defects. No moving-pole domination, granted L1 limit,
Fourier coefficient formula or flow hypothesis is assumed.

The pole is removed only from a genuine Haar-null singleton. Absolute
integrability precedes subtraction of the tested Fourier integrals;
unit Fourier characters give actual convergence of every coefficient.
The nonzero coefficient VALUES still require the separate regularized
logarithm series calculation.
-/

noncomputable section
namespace EulerLean.Patch.CircularLogAbelLimit
open Set Filter MeasureTheory Complex CircularLogFourier
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)

theorem kernel_integral_zero {a : ℂ} (ha : ‖a‖ ≤ 1) : (∫ x : 𝕋, CircularLogFourier.kernel a x ∂Haar) = 0 := by
  simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul] using fourierCoeff_zero ha

theorem fourier_one_eq_one_iff (x : 𝕋) : fourier 1 x = 1 ↔ x = 0 := by
  constructor
  · intro hx
    apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
    apply Subtype.ext
    have h0 : fourier 1 (0 : 𝕋) = 1 := by simp
    simpa only [← fourier_one, h0] using hx
  · rintro rfl
    simp

def defect (r : ℝ) (x : 𝕋) : ℝ := Real.log 2 - (CircularLogFourier.kernel (r : ℂ) x).re

theorem defect_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x : 𝕋) : 0 ≤ defect r x := by
  have hn : ‖fourier 1 x - (r : ℂ)‖ ≤ 2 := by
    have hb := norm_sub_le (fourier 1 x) (r : ℂ)
    have hunit : ‖fourier 1 x‖ = 1 := by simp [fourier_apply, Circle.norm_coe]
    rw [hunit, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] at hb
    linarith only [hb, hr.2]
  dsimp only [defect, CircularLogFourier.kernel, Complex.ofReal_re]
  apply sub_nonneg.mpr
  by_cases hz : fourier 1 x - (r : ℂ) = 0
  · rw [hz, norm_zero, Real.log_zero]
    exact Real.log_nonneg (by norm_num)
  · exact Real.log_le_log (norm_pos_iff.mpr hz) hn

theorem integrable_defect (r : ℝ) : Integrable (defect r) Haar :=
  (integrable_const _).sub (Complex.reCLM.integrable_comp (integrable_kernel (r : ℂ)))

theorem integral_defect {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ x : 𝕋, defect r x ∂Haar) = Real.log 2 := by
  have hn : ‖(r : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
  change (∫ x : 𝕋, Real.log 2 - Complex.reCLM (CircularLogFourier.kernel (r : ℂ) x) ∂Haar) = Real.log 2
  rw [integral_sub (integrable_const _) (Complex.reCLM.integrable_comp (integrable_kernel _)),
    Complex.reCLM.integral_comp_comm (integrable_kernel _), kernel_integral_zero hn]
  simp

theorem defect_tendsto {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    {x : 𝕋} (hx : x ≠ 0) : Tendsto (fun n => defect (r n) x) atTop (𝓝 (defect 1 x)) := by
  have hx1 : fourier 1 x ≠ 1 := fun he => hx ((fourier_one_eq_one_iff x).mp he)
  have hh := ((tendsto_const_nhds.sub hr.ofReal).norm).log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1))
  simpa only [defect, CircularLogFourier.kernel, Complex.ofReal_re, Complex.ofReal_one] using tendsto_const_nhds.sub hh


theorem haar_singleton_zero (x : 𝕋) : Haar {x} = 0 := by
  have hv : (volume : Measure 𝕋) {x} = 0 := by
    simpa only [Metric.closedBall_zero, mul_zero,
      min_eq_right Real.two_pi_pos.le, ENNReal.ofReal_zero] using
      (AddCircle.volume_closedBall (T := 2 * Real.pi) (x := x) 0)
  rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

theorem ae_ne_zero : ∀ᵐ x ∂Haar, x ≠ (0 : 𝕋) := by
  simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using haar_singleton_zero (0 : 𝕋)

theorem kernel_difference_norm (r : ℝ) (x : 𝕋) :
    ‖CircularLogFourier.kernel (r : ℂ) x - CircularLogFourier.kernel 1 x‖ =
      ‖defect r x - defect 1 x‖ := by
  simp only [CircularLogFourier.kernel, defect, Complex.ofReal_re, Complex.ofReal_one]
  rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
  congr 1
  ring

theorem tendsto_integral_norm_sub {r : ℕ → ℝ}
    (hrange : ∀ n, r n ∈ Icc (0 : ℝ) 1) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x : 𝕋,
      ‖CircularLogFourier.kernel (r n : ℂ) x - CircularLogFourier.kernel 1 x‖ ∂Haar) atTop (𝓝 0) := by
  have hnorm (n : ℕ) : (∫ x : 𝕋, ‖defect (r n) x‖ ∂Haar) = ∫ x : 𝕋, ‖defect 1 x‖ ∂Haar := by
    simp_rw [Real.norm_of_nonneg (defect_nonneg (hrange n) _),
      Real.norm_of_nonneg (defect_nonneg (show (1 : ℝ) ∈ Icc 0 1 by norm_num) _)]
    rw [integral_defect (hrange n), integral_defect (by norm_num : (1 : ℝ) ∈ Icc 0 1)]
  have hconv : ∀ᵐ x ∂Haar, Tendsto (fun n => defect (r n) x) atTop (𝓝 (defect 1 x)) :=
    ae_ne_zero.mono fun x hx => defect_tendsto hr hx
  have hh := EulerLean.Flow.RegularFlowStrongTransport.tendsto_integral_norm_sub_of_norm_integral_eq
    (fun n => integrable_defect (r n)) (integrable_defect 1) hnorm hconv
  simpa only [kernel_difference_norm] using hh

theorem coefficient_difference_bound (a b : ℂ) (m : ℤ) :
    ‖fourierCoeff (CircularLogFourier.kernel a) m - fourierCoeff (CircularLogFourier.kernel b) m‖ ≤
      ∫ x : 𝕋, ‖CircularLogFourier.kernel a x - CircularLogFourier.kernel b x‖ ∂Haar := by
  have ha := (integrable_kernel a).fourier_smul (-m)
  have hb := (integrable_kernel b).fourier_smul (-m)
  rw [fourierCoeff, fourierCoeff, ← integral_sub ha hb]
  calc
    _ ≤ ∫ x : 𝕋,
        ‖fourier (-m) x • CircularLogFourier.kernel a x - fourier (-m) x • CircularLogFourier.kernel b x‖ ∂Haar :=
      norm_integral_le_integral_norm _
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      change ‖fourier (-m) x • CircularLogFourier.kernel a x -
        fourier (-m) x • CircularLogFourier.kernel b x‖ =
        ‖CircularLogFourier.kernel a x - CircularLogFourier.kernel b x‖
      rw [← smul_sub, norm_smul]
      simp only [fourier_apply, Circle.norm_coe, one_mul])

theorem tendsto_fourierCoeff {r : ℕ → ℝ} (hrange : ∀ n, r n ∈ Icc (0 : ℝ) 1)
    (hr : Tendsto r atTop (𝓝 1)) (m : ℤ) :
    Tendsto (fun n => fourierCoeff (CircularLogFourier.kernel (r n : ℂ)) m) atTop
      (𝓝 (fourierCoeff (CircularLogFourier.kernel 1) m)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => coefficient_difference_bound (r n : ℂ) 1 m) (tendsto_integral_norm_sub hrange hr)

end EulerLean.Patch.CircularLogAbelLimit
