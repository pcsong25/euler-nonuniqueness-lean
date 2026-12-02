import EulerLean.Patch.RegularLogSeriesVelocity
import EulerLean.Patch.WienerRadialProjection
import Mathlib.Tactic

/-!
# Actual one-angle first-order circular velocity coefficients

Source PDF p.83. The literal multiplier is I*epsilon*sign(m + 1)*f_m,
shifted by +1, minus the zero-frequency coefficient I*epsilon*f_(-1).
The sign is bounded by one, so the L0 convolution has genuinely cancelled
the tangent derivative: at EVERY natural order, the input and output use
that SAME order. No extra input derivative is required for its bound.

Actual weighted summability precedes shift, subtraction and every norm
bound. The bound is |epsilon|*(2^k*exp(rho)+1)*E_k. For source W1 input,
actual absolutely summable Fourier reconstruction equals the proved
first-order 0..2*pi velocity integral at EVERY real angle. The exceptional
m=-1 zero and its separate regular-log correction are both retained.

The de-rotated tangential coefficient operation is the physical REAL-linear
projection realPart((-I)*shift(-1)L). Its reconstruction is exactly the
imaginary part of exp(-I*theta)*actual linear velocity, with genuine weighted
sums and explicit same-order bounds. Actual subtraction gives the matching
difference estimates for both outputs. This is not a Frechet derivative
of the full singular contour map or a contour evolution theorem.
-/

noncomputable section
namespace EulerLean.Patch.CircularLinearVelocityCoefficients
open CircularMultiplier WienerRadialProjection WienerLogDifference WienerLogSeries
open CircularLogSeriesVelocity FourierAngularDerivative Complex
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def multiplier (ε : ℝ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  Complex.I * (ε : ℂ) * ((m + 1).sign : ℂ) * f m

def coefficients (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  shift 1 (multiplier ε f) - Pi.single 0 (Complex.I * (ε : ℂ) * f (-1))

def tangential (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  WienerRadialProjection.realPart ((-Complex.I) • shift (-1) (coefficients ε f))

theorem norm_multiplier_le (ε : ℝ) (f : ℤ → ℂ) (m : ℤ) :
    ‖multiplier ε f m‖ ≤ |ε| * ‖f m‖ := by
  simp only [multiplier,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sign_le (m + 1)) (abs_nonneg ε)) (norm_nonneg (f m))

theorem multiplier_weighted (ρ : ℝ) (k : ℕ) (ε : ℝ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖multiplier ε f m‖) ∧
      wienerNorm ρ k (multiplier ε f) ≤ |ε| * wienerNorm ρ k f := by
  have hb (m : ℤ) : weight ρ k m * ‖multiplier ε f m‖ ≤ |ε| * (weight ρ k m * ‖f m‖) := by
    have h := mul_le_mul_of_nonneg_left (norm_multiplier_le ε f m) (weight_pos ρ k m).le
    nlinarith only [h]
  have hs := (hf.mul_left |ε|).of_nonneg_of_le
    (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)) hb
  exact ⟨hs,(Summable.tsum_le_tsum hb hs (hf.mul_left |ε|)).trans_eq (hf.tsum_mul_left _)⟩

theorem summable_norm_multiplier {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (ε : ℝ) :
    Summable (fun m => ‖multiplier ε f m‖) :=
  (hf.mul_left |ε|).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_multiplier_le ε f)

theorem single_zero_weighted (ρ : ℝ) (k : ℕ) (c : ℂ) :
    Summable (fun m => weight ρ k m * ‖(Pi.single 0 c : ℤ → ℂ) m‖) ∧
      wienerNorm ρ k (Pi.single 0 c) = ‖c‖ := by
  classical
  have he (m : ℤ) : weight ρ k m * ‖(Pi.single 0 c : ℤ → ℂ) m‖ = if m=0 then ‖c‖ else 0 := by
    by_cases hm : m=0 <;> simp [hm,weight]
  simp_rw [wienerNorm,he]
  exact ⟨(hasSum_ite_eq (0:ℤ) ‖c‖).summable,(hasSum_ite_eq (0:ℤ) ‖c‖).tsum_eq⟩

theorem weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (ε : ℝ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖coefficients ε f m‖) ∧
      wienerNorm ρ k (coefficients ε f) ≤
        |ε| * ((2:ℝ)^k * Real.exp ρ+1) * wienerNorm ρ k f := by
  have hm := multiplier_weighted ρ k ε hf
  have hshift := shift_weighted hρ k 1 hm.1
  have hsingle := single_zero_weighted ρ k (Complex.I*(ε:ℂ)*f (-1))
  have hs := weighted_sub (weight ρ k) (fun m => (weight_pos ρ k m).le) _ _ hshift.1 hsingle.1
  have hfpoint : ‖f (-1)‖ ≤ wienerNorm ρ k f :=
    (le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ k (-1))).trans
      (hf.le_tsum (-1) (fun m _ => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _)))
  have hsbound : wienerNorm ρ k (Pi.single 0 (Complex.I*(ε:ℂ)*f (-1))) ≤ |ε| * wienerNorm ρ k f := by
    rw [hsingle.2]
    simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hfpoint (abs_nonneg ε)
  have hpoint (m : ℤ) : weight ρ k m * ‖coefficients ε f m‖ ≤
      weight ρ k m * ‖shift 1 (multiplier ε f) m‖+
        weight ρ k m * ‖(Pi.single 0 (Complex.I*(ε:ℂ)*f (-1)) : ℤ→ℂ) m‖ := by
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos ρ k m).le).trans_eq (by ring)
  have hb := Summable.tsum_le_tsum hpoint hs (hshift.1.add hsingle.1)
  rw [hshift.1.tsum_add hsingle.1] at hb
  have hmain := hshift.2.trans (mul_le_mul_of_nonneg_left hm.2 (weight_pos ρ k 1).le)
  have he : weight ρ k 1 = (2:ℝ)^k * Real.exp ρ := by norm_num [weight]
  rw [he] at hmain
  change wienerNorm ρ k (coefficients ε f) ≤ wienerNorm ρ k (shift 1 (multiplier ε f))+
    wienerNorm ρ k (Pi.single 0 (Complex.I*(ε:ℂ)*f (-1))) at hb
  exact ⟨hs,(hb.trans (add_le_add hmain hsbound)).trans_eq (by ring)⟩

theorem coefficients_sub (ε : ℝ) (f g : ℤ → ℂ) :
    coefficients ε f - coefficients ε g = coefficients ε (f - g) := by
  classical
  funext m
  simp only [coefficients,multiplier,shift,Pi.sub_apply,Pi.single_apply]
  split_ifs <;> ring

theorem weighted_difference {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (ε : ℝ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖))
    (hg : Summable (fun m => weight ρ k m * ‖g m‖)) :
    Summable (fun m => weight ρ k m * ‖(coefficients ε f - coefficients ε g) m‖) ∧
      wienerNorm ρ k (coefficients ε f - coefficients ε g) ≤
        |ε| * ((2:ℝ)^k * Real.exp ρ+1) * wienerNorm ρ k (f - g) := by
  rw [coefficients_sub]
  exact weighted_bound hρ k ε (weighted_sub _ (fun m => (weight_pos ρ k m).le) f g hf hg)


theorem reconstruct_shift_multiplier {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (ε θ : ℝ) :
    FourierReconstruction.reconstruct (shift 1 (multiplier ε f)) (θ : 𝕋) =
      ∑' m : ℤ, velocityTerm ε f m θ := by
  have hm := summable_norm_multiplier hf ε
  have hp := (FourierReconstruction.hasSum_apply hm (θ : 𝕋)).summable
  rw [reconstruct_shift 1 hm]
  change fourier 1 (θ : 𝕋) * FourierReconstruction.reconstruct (multiplier ε f) (θ : 𝕋) = _
  rw [FourierReconstruction.apply_eq_tsum hm,← hp.tsum_mul_left]
  apply tsum_congr
  intro m
  have he : fourier 1 (θ : 𝕋) * fourier m (θ : 𝕋) = fourier (m + 1) (θ : 𝕋) := by
    rw [fourier_add]
    ring
  calc
    _ = multiplier ε f m * (fourier 1 (θ : 𝕋) * fourier m (θ : 𝕋)) := by ring
    _ = multiplier ε f m * fourier (m + 1) (θ : 𝕋) := by rw [he]
    _ = _ := by simp only [multiplier,velocityTerm,LogKernelConvolution.boundaryMode,
      CircularLogFourier.fourier_coe_source]

theorem reconstruct_actual {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (ε θ : ℝ) :
    FourierReconstruction.reconstruct (coefficients ε f) (θ : 𝕋) =
      RegularLogSeriesVelocity.totalVelocity ε f θ := by
  classical
  have hc := summability_of_weighted hρ hf
  have hm := summable_norm_multiplier hc.1 ε
  have hshift : Summable (fun m => ‖shift 1 (multiplier ε f) m‖) :=
    hm.comp_injective (fun _ _ h => sub_left_inj.mp h)
  have hδ : Summable (fun m : ℤ => ‖(Pi.single 0 1 : ℤ→ℂ) m‖) := by
    simpa only [weight,Int.cast_zero,abs_zero,zero_mul,Real.exp_zero,one_mul,one_pow,pow_zero,mul_one] using
      (single_zero_weighted 0 0 1).1
  let c := Complex.I*(ε:ℂ)*f (-1)
  have hn : Summable (fun m => ‖((-c:ℂ) • (Pi.single 0 1 : ℤ→ℂ)) m‖) := by
    simpa only [Pi.smul_apply,norm_smul] using hδ.mul_left ‖-c‖
  have he : coefficients ε f = shift 1 (multiplier ε f)+(-c:ℂ) • (Pi.single 0 1 : ℤ→ℂ) := by
    funext m
    simp only [coefficients,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.single_apply]
    split_ifs <;> simp only [mul_one,mul_zero,c] <;> ring
  have hv : RegularLogSeriesVelocity.totalVelocity ε f θ =
      (∑' m : ℤ, velocityTerm ε f m θ)-c := by
    simpa only [velocityTerm,LogKernelConvolution.boundaryMode,Int.cast_add,Int.cast_one,c] using
      (RegularLogSeriesVelocity.combined_first_order_kernel hρ hf ε θ).2.2
  rw [he,FourierReconstruction.reconstruct_add hshift hn,
    FourierReconstruction.reconstruct_smul hδ,WienerRadialProjection.reconstruct_single]
  simp only [one_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,fourier_zero,mul_one]
  rw [reconstruct_shift_multiplier hc.1 ε θ,hv]
  ring


theorem tangential_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (ε : ℝ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖tangential ε f m‖) ∧
      wienerNorm ρ k (tangential ε f) ≤
        |ε| * ((2:ℝ)^k * Real.exp ρ) * ((2:ℝ)^k * Real.exp ρ+1) * wienerNorm ρ k f := by
  have hC := weighted_bound hρ k ε hf
  have hS := shift_weighted hρ k (-1) hC.1
  have hI : Summable (fun m => weight ρ k m * ‖((-Complex.I) • shift (-1) (coefficients ε f)) m‖) := by
    simpa only [Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul] using hS.1
  have he : wienerNorm ρ k ((-Complex.I) • shift (-1) (coefficients ε f)) =
      wienerNorm ρ k (shift (-1) (coefficients ε f)) := by
    simp only [wienerNorm,Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul]
  have hR := realPart_weighted ρ k hI
  rw [he] at hR
  have hb := hS.2.trans (mul_le_mul_of_nonneg_left hC.2 (weight_pos ρ k (-1)).le)
  have hw : weight ρ k (-1) = (2:ℝ)^k * Real.exp ρ := by norm_num [weight]
  rw [hw] at hb
  exact ⟨hR.1,(hR.2.trans hb).trans_eq (by ring)⟩

theorem actual_tangential {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (ε θ : ℝ) :
    angular (tangential ε f) θ =
      (((Complex.exp (-Complex.I * θ) * RegularLogSeriesVelocity.totalVelocity ε f θ).im : ℝ):ℂ) := by
  have hW := (weighted_bound hρ 1 ε hf).1
  have hC : Summable (fun m => ‖coefficients ε f m‖) := hW.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m))
  have hS : Summable (fun m => ‖shift (-1) (coefficients ε f) m‖) :=
    hC.comp_injective (fun _ _ h => sub_left_inj.mp h)
  have hI : Summable (fun m => ‖((-Complex.I) • shift (-1) (coefficients ε f)) m‖) := by
    simpa only [Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul] using hS
  rw [angular,tangential,reconstruct_realPart hI,FourierReconstruction.reconstruct_smul hS,
    reconstruct_shift (-1) hC]
  simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,
    reconstruct_actual hρ hf ε θ]
  have he : fourier (-1) (θ : 𝕋) = Complex.exp (-Complex.I * θ) := by
    rw [CircularLogFourier.fourier_coe_source]
    congr 1
    push_cast
    ring
  rw [he]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]


theorem tangential_sub (ε : ℝ) (f g : ℤ → ℂ) :
    tangential ε f - tangential ε g = tangential ε (f - g) := by
  rw [tangential,tangential,tangential,← coefficients_sub]
  funext m
  simp only [WienerRadialProjection.realPart,WienerReality.coefficientReflection,shift,
    Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Complex.star_def,mul_sub,map_sub]
  ring

theorem tangential_difference {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (ε : ℝ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖))
    (hg : Summable (fun m => weight ρ k m * ‖g m‖)) :
    Summable (fun m => weight ρ k m * ‖(tangential ε f - tangential ε g) m‖) ∧
      wienerNorm ρ k (tangential ε f - tangential ε g) ≤
        |ε| * ((2:ℝ)^k * Real.exp ρ) * ((2:ℝ)^k * Real.exp ρ+1) * wienerNorm ρ k (f - g) := by
  rw [tangential_sub]
  exact tangential_weighted hρ k ε (weighted_sub _ (fun m => (weight_pos ρ k m).le) f g hf hg)

end EulerLean.Patch.CircularLinearVelocityCoefficients
