/-
Genuine Fourier coefficients for the disk exterior forcing, PDF85.
The negative modes are the actual extension by zero of c_(n+1) at
frequency -(n+2). True summability precedes reindexing and reconstruction.
The source real-part operation supplies physical real symmetry, with
the modes0,+1,-1 genuinely zero. The primary proved radius derivative
gain converts the actual sum2^n|c_n| into a uniform order-one bound for
0<=rho<=1/4. Identification with the actual exterior field is separate.
-/
import EulerLean.Patch.DiskExteriorMean
import EulerLean.Patch.WienerDerivativeGain
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace EulerLean.Patch.DiskForcingCoefficients
open Set FourierReconstruction WienerRadialProjection WienerReality CircularMultiplier
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

def mode (n : ℕ) : ℤ := -((n:ℤ)+2)
def complexCoefficients (c : ℕ → ℂ) : ℤ → ℂ := Function.extend mode (fun n => c (n+1)) 0
def coefficients (c : ℕ → ℂ) : ℤ → ℂ := WienerRadialProjection.realPart (complexCoefficients c)
def boundConstant : ℝ := 2*WienerDerivativeGain.gainConstant (1/4) (Real.log 2)

theorem mode_injective : Function.Injective mode := by
  intro n m h
  dsimp [mode] at h
  omega

theorem complex_at_mode (c : ℕ → ℂ) (n : ℕ) : complexCoefficients c (mode n)=c (n+1) :=
  mode_injective.extend_apply _ _ n

theorem complex_outside (c : ℕ → ℂ) (m : ℤ) (hm : m∉range mode) : complexCoefficients c m=0 :=
  Function.extend_apply' _ _ _ hm

theorem complex_low (c : ℕ → ℂ) (m : ℤ) (hm : |(m:ℝ)|<2) : complexCoefficients c m=0 := by
  apply complex_outside
  rintro ⟨n,hn⟩
  have hl : (-2:ℤ)<m := by exact_mod_cast (abs_lt.mp hm).1
  dsimp [mode] at hn
  omega

theorem low_zero (c : ℕ → ℂ) (m : ℤ) (hm : |(m:ℝ)|<2) : coefficients c m=0 := by
  have hneg : |((-m:ℤ):ℝ)|<2 := by simpa only [Int.cast_neg,abs_neg] using hm
  simp only [coefficients,WienerRadialProjection.realPart,coefficientReflection,Pi.smul_apply,Pi.add_apply,
    complex_low c m hm,complex_low c (-m) hneg,star_zero,add_zero,smul_zero]

theorem reality (c : ℕ → ℂ) (m : ℤ) : coefficients c (-m)=star (coefficients c m) := by
  simp only [coefficients,WienerRadialProjection.realPart,coefficientReflection,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    star_mul,star_add,star_star,neg_neg]
  norm_num
  ring

theorem complex_summable {c : ℕ → ℂ} (hc : Summable (fun n => ‖c (n+1)‖)) :
    Summable (fun m => ‖complexCoefficients c m‖) := by
  apply (mode_injective.summable_iff (fun m hm => by rw [complex_outside c m hm,norm_zero])).mp
  simpa only [Function.comp_def,complex_at_mode] using hc

theorem complex_hasSum {c : ℕ → ℂ} (hc : Summable (fun n => ‖c (n+1)‖)) (θ : 𝕋) :
    HasSum (fun n => c (n+1)*fourier (mode n) θ) (reconstruct (complexCoefficients c) θ) := by
  have hh := (mode_injective.hasSum_iff (fun m hm => by rw [complex_outside c m hm,zero_mul])).mpr
    (hasSum_apply (complex_summable hc) θ)
  simpa only [Function.comp_def,complex_at_mode] using hh

theorem log_two_gap : (1/4:ℝ)<Real.log 2 := by linarith only [Real.log_two_gt_d9]

theorem boundConstant_pos : 0<boundConstant := by
  exact mul_pos (by norm_num) (WienerDerivativeGain.gainConstant_pos log_two_gap)

theorem log_weight_at_mode (n : ℕ) : weight (Real.log 2) 0 (mode n)=2*(2:ℝ)^(n+1) := by
  have hn : 0≤(n:ℝ)+2 := by positivity
  simp only [weight,mode,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,abs_neg,
    abs_of_nonneg hn,pow_zero,one_mul]
  rw [mul_comm (Real.log 2),show (n:ℝ)+2=((n+2:ℕ):ℝ) by push_cast; rfl,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem complex_log_weighted {c : ℕ → ℂ}
    (hc : Summable (fun n => (2:ℝ)^(n+1)*‖c (n+1)‖)) :
    Summable (fun m => weight (Real.log 2) 0 m*‖complexCoefficients c m‖) ∧
      wienerNorm (Real.log 2) 0 (complexCoefficients c)=
        2*∑' n,(2:ℝ)^(n+1)*‖c (n+1)‖ := by
  have hz (m : ℤ) (hm : m∉range mode) :
      weight (Real.log 2) 0 m*‖complexCoefficients c m‖=0 := by
    rw [complex_outside c m hm,norm_zero,mul_zero]
  have hs : Summable (fun m => weight (Real.log 2) 0 m*‖complexCoefficients c m‖) := by
    apply (mode_injective.summable_iff hz).mp
    simpa only [Function.comp_def,complex_at_mode,log_weight_at_mode,mul_assoc] using hc.mul_left 2
  refine ⟨hs,?_⟩
  have he := mode_injective.tsum_eq (f := fun m => weight (Real.log 2) 0 m*‖complexCoefficients c m‖)
    (fun m hm => by by_contra hn; exact hm (hz m hn))
  change (∑' m,weight (Real.log 2) 0 m*‖complexCoefficients c m‖)=_
  rw [← he]
  simp only [complex_at_mode,log_weight_at_mode,mul_assoc]
  exact hc.tsum_mul_left 2

theorem weighted_bound {ρ : ℝ} (hρ : ρ≤1/4) {c : ℕ → ℂ}
    (hc : Summable (fun n => (2:ℝ)^(n+1)*‖c (n+1)‖)) :
    Summable (fun m => weight ρ 1 m*‖coefficients c m‖) ∧
      wienerNorm ρ 1 (coefficients c)≤boundConstant*(∑' n,(2:ℝ)^(n+1)*‖c (n+1)‖) := by
  have hl := complex_log_weighted hc
  have hg := WienerDerivativeGain.weighted_bound log_two_gap 0 hl.1
  have hp (m : ℤ) : weight ρ 1 m≤weight (1/4) 1 m := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hρ (abs_nonneg _))) (by positivity)
  have hs := hg.1.of_nonneg_of_le (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
    (fun m => mul_le_mul_of_nonneg_right (hp m) (norm_nonneg _))
  have hr := realPart_weighted ρ 1 hs
  refine ⟨hr.1,hr.2.trans ?_⟩
  have hn := Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right (hp m) (norm_nonneg _)) hs hg.1
  change wienerNorm ρ 1 (complexCoefficients c)≤_ at hn
  exact hn.trans (hg.2.trans_eq (by rw [hl.2]; unfold boundConstant; ring))

end EulerLean.Patch.DiskForcingCoefficients
