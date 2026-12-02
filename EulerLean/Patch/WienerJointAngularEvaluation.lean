/-
Genuine joint C1 angular evaluation at a positive analytic radius.
The actual coefficient-evaluation CLMs have summable exponential bounds,
as do their true angular derivatives. Their Banach sum is differentiated
by the primary smooth-series theorem before identifying it with the
literal Fourier reconstruction. Real CLM evaluation then proves joint C1
in the weighted coefficient vector and angle. This supplies actual joint
radius regularity for a genuine C1 Banach coefficient path; no contour
regularity, boundary ODE or transport conclusion is assumed.
-/
import EulerLean.Patch.WienerAngularEvaluation
import EulerLean.Patch.FourierAngularDerivative
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace EulerLean.Patch.WienerJointAngularEvaluation
open Set Filter WeightedWienerSpace CircularMultiplier WienerProjections FourierReconstruction FourierAngularDerivative
open scoped Topology
local notation "E" => Space ℤ

def coefficient (σ : ℝ) (m : ℤ) : E →L[ℝ] ℂ := (coefficientCLM (weight σ 1) m).restrictScalars ℝ
def term (σ : ℝ) (m : ℤ) (θ : ℝ) : E →L[ℝ] ℂ :=
  Complex.exp (Complex.I*((m:ℝ):ℂ)*(θ:ℂ)) • coefficient σ m
def derivativeTerm (σ : ℝ) (m : ℤ) (θ : ℝ) : E →L[ℝ] ℂ :=
  (Complex.I*((m:ℝ):ℂ)*Complex.exp (Complex.I*((m:ℝ):ℂ)*(θ:ℂ))) • coefficient σ m
def operator (σ : ℝ) (θ : ℝ) : E →L[ℝ] ℂ := ∑'m:ℤ,term σ m θ

theorem summable_exponential {σ : ℝ} (hσ : 0<σ) :
    Summable (fun m:ℤ=>Real.exp (-σ*|(m:ℝ)|)) := by
  have hn : Summable (fun n:ℕ=>Real.exp (-σ*(n:ℝ))) := by
    simpa only [mul_neg,neg_mul,mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hσ)
  have hnabs : Summable (fun n:ℕ=>Real.exp (-σ*|(n:ℝ)|)) :=
    hn.congr (fun n=>by rw [abs_of_nonneg (show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n)])
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.cast_natCast] using hnabs
  · simpa only [Int.cast_neg,Int.cast_natCast,abs_neg] using hnabs

theorem coefficient_norm_le (σ : ℝ) (m : ℤ) : ‖coefficient σ m‖≤(weight σ 1 m)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (weight_pos σ 1 m).le)
  intro g
  change ‖coefficients (weight σ 1) g m‖≤(weight σ 1 m)⁻¹*‖g‖
  apply (le_inv_mul_iff₀ (weight_pos σ 1 m)).mpr
  have hh := (summable_coefficients (weight_pos σ 1) g).le_tsum m
    (fun n _=>mul_nonneg (weight_pos σ 1 n).le (norm_nonneg _))
  rwa [←norm_eq_weighted_sum (weight_pos σ 1) g] at hh

theorem exponential_weight (σ : ℝ) (m : ℤ) :
    Real.exp (-σ*|(m:ℝ)|)*weight σ 1 m=1+|(m:ℝ)| := by
  unfold weight
  rw [pow_one]
  calc
    _ = (1+|(m:ℝ)|)*(Real.exp (-σ*|(m:ℝ)|)*Real.exp (σ*|(m:ℝ)|)) := by ring
    _ = _ := by rw [←Real.exp_add,show -σ*|(m:ℝ)|+σ*|(m:ℝ)|=0 by ring,Real.exp_zero,mul_one]

theorem term_bound (σ : ℝ) (m : ℤ) (θ : ℝ) : ‖term σ m θ‖≤Real.exp (-σ*|(m:ℝ)|) := by
  rw [term,norm_smul,norm_character_exp,one_mul]
  apply (coefficient_norm_le σ m).trans
  rw [inv_eq_one_div,div_le_iff₀ (weight_pos σ 1 m),exponential_weight]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem derivative_bound (σ : ℝ) (m : ℤ) (θ : ℝ) :
    ‖derivativeTerm σ m θ‖≤Real.exp (-σ*|(m:ℝ)|) := by
  rw [derivativeTerm,norm_smul,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,norm_character_exp,mul_one]
  apply (mul_le_mul_of_nonneg_left (coefficient_norm_le σ m) (abs_nonneg _)).trans
  rw [←div_eq_mul_inv,div_le_iff₀ (weight_pos σ 1 m),exponential_weight]
  exact le_add_of_nonneg_left zero_le_one

theorem term_hasDerivAt (σ : ℝ) (m : ℤ) (θ : ℝ) :
    HasDerivAt (term σ m) (derivativeTerm σ m θ) θ :=
  (hasDerivAt_character_exp m θ).smul_const (coefficient σ m)

theorem operator_hasDerivAt {σ : ℝ} (hσ : 0<σ) (θ : ℝ) :
    HasDerivAt (operator σ) (∑'m:ℤ,derivativeTerm σ m θ) θ := by
  have h0 : Summable (fun m:ℤ=>term σ m 0) :=
    (summable_exponential hσ).of_norm_bounded (fun m=>term_bound σ m 0)
  exact hasDerivAt_tsum (summable_exponential hσ) (term_hasDerivAt σ) (derivative_bound σ) h0 θ

theorem contDiff_operator {σ : ℝ} (hσ : 0<σ) : ContDiff ℝ 1 (operator σ) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun θ=>(operator_hasDerivAt hσ θ).differentiableAt,?_⟩
  have he : deriv (operator σ)=(fun θ=>∑'m:ℤ,derivativeTerm σ m θ) :=
    funext (fun θ=>(operator_hasDerivAt hσ θ).deriv)
  rw [he]
  apply continuous_tsum ?_ (summable_exponential hσ) (derivative_bound σ)
  intro m
  unfold derivativeTerm
  fun_prop

theorem operator_apply {σ : ℝ} (hσ : 0<σ) (g : E) (θ : ℝ) :
    operator σ θ g=angular (coefficients (weight σ 1) g) θ := by
  have hsum : Summable (fun m:ℤ=>term σ m θ) :=
    (summable_exponential hσ).of_norm_bounded (fun m=>term_bound σ m θ)
  unfold operator
  change (ContinuousLinearMap.apply ℝ ℂ g) (∑'m:ℤ,term σ m θ)=_
  rw [(ContinuousLinearMap.apply ℝ ℂ g).map_tsum hsum,
    angular_eq_tsum (WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hσ.le 1) g)]
  apply tsum_congr
  intro m
  change Complex.exp (Complex.I*((m:ℝ):ℂ)*(θ:ℂ))*coefficients (weight σ 1) g m=_
  ring

theorem contDiff_joint {σ : ℝ} (hσ : 0<σ) :
    ContDiff ℝ 1 (fun p:E×ℝ=>angular (coefficients (weight σ 1) p.1) p.2) := by
  have hh := ((contDiff_operator hσ).comp contDiff_snd).clm_apply
    (contDiff_fst : ContDiff ℝ 1 (Prod.fst:E×ℝ→E))
  simpa only [Function.comp_def,operator_apply hσ] using hh

end EulerLean.Patch.WienerJointAngularEvaluation
