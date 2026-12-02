import EulerLean.Patch.FourierReconstructionProduct
import EulerLean.Patch.WienerReality
import EulerLean.Patch.WienerLogDifference
import EulerLean.Patch.RadialNormalProjection

/-!
# Actual physical radial projection of a complex velocity series

Source PDF pp.83--84. A frequency shift is actual convolution with a single
mode; true weighted summability and the source weight laws bound its norm.
Coefficient conjugate-reflection preserves every actual Wiener norm. Their
half-sum reconstructs the genuine REAL PART of the same continuous function,
with weighted norm at most one times the input norm.

De-rotation followed by this real-part projection reconstructs the ACTUAL
radial inner product with the unit direction. The weighted operator costs
at most 2^k*exp(rho), independent of the graph and its higher derivatives.
These are physical real-linear operations. No complex-holomorphic extension
of the real-part operator, contour PDE or full nonlinear equation is claimed.
-/

noncomputable section
namespace EulerLean.Patch.WienerRadialProjection
open CircularMultiplier WienerConvolution WienerProjections WienerReality FourierReconstruction
open WienerLogDifference WienerLogSeries
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def shift (d : ℤ) (f : ℤ → ℂ) (m : ℤ) : ℂ := f (m - d)
def realPart (f : ℤ → ℂ) : ℤ → ℂ := (1 / 2 : ℂ) • (f + coefficientReflection f)
def radial (f : ℤ → ℂ) : ℤ → ℂ := realPart (shift (-1) f)

theorem shift_eq_convolution (d : ℤ) (f : ℤ → ℂ) : shift d f = convolution (Pi.single d 1) f := by
  classical
  funext m
  rw [convolution_eq_tsum_sub, tsum_eq_single d]
  · simp only [Pi.single_eq_same, one_mul, shift]
  · intro n hn
    rw [Pi.single_eq_of_ne hn, zero_mul]

theorem single_weighted (ρ : ℝ) (k : ℕ) (d : ℤ) :
    Summable (fun m : ℤ => weight ρ k m * ‖(Pi.single d 1 : ℤ → ℂ) m‖) ∧
      wienerNorm ρ k (Pi.single d 1) = weight ρ k d := by
  classical
  have he (m : ℤ) : weight ρ k m * ‖(Pi.single d 1 : ℤ → ℂ) m‖ =
      if m = d then weight ρ k d else 0 := by
    by_cases hm : m = d <;> simp [hm]
  simp_rw [wienerNorm, he]
  exact ⟨(hasSum_ite_eq d (weight ρ k d)).summable, (hasSum_ite_eq d (weight ρ k d)).tsum_eq⟩

theorem shift_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (d : ℤ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖shift d f m‖) ∧
      wienerNorm ρ k (shift d f) ≤ weight ρ k d * wienerNorm ρ k f := by
  have hδ := single_weighted ρ k d
  have hb := weighted_algebra_bound (weight ρ k) (one_le_weight hρ k)
    (weight_submultiplicative hρ k) (Pi.single d 1) f hδ.1 hf
  rw [shift_eq_convolution]
  exact ⟨hb.2.1, hb.2.2.trans_eq (by
    change wienerNorm ρ k (Pi.single d 1) * wienerNorm ρ k f = _
    rw [hδ.2])⟩

theorem reconstruct_single (d : ℤ) (c : ℂ) : reconstruct (Pi.single d c) = c • fourier d := by
  classical
  rw [reconstruct, tsum_eq_single d]
  · rw [Pi.single_eq_same]
  · intro n hn
    rw [Pi.single_eq_of_ne hn, zero_smul]

theorem reconstruct_shift (d : ℤ) {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) :
    reconstruct (shift d f) = fourier d * reconstruct f := by
  have hδ : Summable (fun m : ℤ => ‖(Pi.single d 1 : ℤ → ℂ) m‖) := by
    classical
    simpa only [Pi.single_apply, apply_ite, norm_one, norm_zero] using (hasSum_ite_eq d (1 : ℝ)).summable
  rw [shift_eq_convolution, FourierReconstructionProduct.reconstruct_convolution hδ hf,
    reconstruct_single, one_smul]

theorem reflection_weighted (ρ : ℝ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖coefficientReflection f m‖) ∧
      wienerNorm ρ k (coefficientReflection f) = wienerNorm ρ k f := by
  have he (m : ℤ) : weight ρ k m * ‖coefficientReflection f m‖ = weight ρ k (-m) * ‖f (-m)‖ := by
    rw [coefficientReflection, norm_star, even_weight]
  refine ⟨(hf.comp_injective neg_injective).congr (fun m => (he m).symm), ?_⟩
  unfold wienerNorm
  simp_rw [he]
  exact (Equiv.neg ℤ).tsum_eq (fun m : ℤ => weight ρ k m * ‖f m‖)

theorem reconstruct_reflection {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : 𝕋) :
    reconstruct (coefficientReflection f) θ = star (reconstruct f θ) := by
  have hr := summable_norm_coefficientReflection hf
  have hs := (hasSum_apply hf θ).summable
  rw [apply_eq_tsum hr θ, apply_eq_tsum hf θ]
  change _ = Complex.conjCLE.toContinuousLinearMap (∑' m, f m * fourier m θ)
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hs,
    ← (Equiv.neg ℤ).tsum_eq (fun m => Complex.conjCLE.toContinuousLinearMap (f m * fourier m θ))]
  apply tsum_congr
  intro m
  simp only [coefficientReflection, Equiv.neg_apply, fourier_neg, Complex.star_def,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem realPart_weighted (ρ : ℝ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖realPart f m‖) ∧
      wienerNorm ρ k (realPart f) ≤ wienerNorm ρ k f := by
  have hr := reflection_weighted ρ k hf
  have ha := weighted_add (weight ρ k) (fun m => (weight_pos ρ k m).le) f (coefficientReflection f) hf hr.1
  have hs : Summable (fun m => weight ρ k m * ‖realPart f m‖) := by
    apply (ha.1.mul_left (1 / 2 : ℝ)).congr
    intro m
    simp only [realPart, Pi.smul_apply, norm_smul]
    norm_num
    ring
  have hc : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hn : wienerNorm ρ k (realPart f) = (1 / 2 : ℝ) * wienerNorm ρ k (f + coefficientReflection f) := by
    simpa only [realPart, Pi.smul_apply, smul_eq_mul, coefficientNorm, wienerNorm, hc] using
      coefficientNorm_const_mul (weight ρ k) (1 / 2 : ℂ) (f + coefficientReflection f)
  refine ⟨hs, ?_⟩
  rw [hn]
  have hb := ha.2
  change wienerNorm ρ k (f + coefficientReflection f) ≤ wienerNorm ρ k f + wienerNorm ρ k (coefficientReflection f) at hb
  rw [hr.2] at hb
  linarith only [hb]

theorem reconstruct_realPart {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : 𝕋) :
    reconstruct (realPart f) θ = ((reconstruct f θ).re : ℂ) := by
  have hr := summable_norm_coefficientReflection hf
  have hfg : Summable (fun m => ‖(f + coefficientReflection f) m‖) :=
    (hf.add hr).of_nonneg_of_le (fun m => norm_nonneg _) (fun m => norm_add_le _ _)
  rw [realPart, reconstruct_smul hfg, reconstruct_add hf hr]
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
    reconstruct_reflection hf θ]
  apply Complex.ext
  · norm_num [Complex.mul_re, Complex.mul_im, Complex.star_def]
    ring
  · norm_num [Complex.mul_re, Complex.mul_im, Complex.star_def]

theorem radial_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖radial f m‖) ∧
      wienerNorm ρ k (radial f) ≤ (2 : ℝ) ^ k * Real.exp ρ * wienerNorm ρ k f := by
  have hs := shift_weighted hρ k (-1) hf
  have hr := realPart_weighted ρ k hs.1
  refine ⟨hr.1, hr.2.trans ?_⟩
  simpa only [weight, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_add_one_eq_two,
    mul_one] using hs.2

theorem reconstruct_radial {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : 𝕋) :
    reconstruct (radial f) θ = (((fourier (-1) θ * reconstruct f θ).re) : ℂ) := by
  have hs : Summable (fun m => ‖shift (-1) f m‖) :=
    hf.comp_injective (fun _ _ h => sub_left_inj.mp h)
  rw [radial, reconstruct_realPart hs θ, reconstruct_shift (-1) hf, ContinuousMap.mul_apply]

theorem actual_radial_inner {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : 𝕋) :
    reconstruct (radial f) θ = ((inner ℝ (fourier 1 θ) (reconstruct f θ)) : ℂ) := by
  rw [reconstruct_radial hf θ, RadialNormalProjection.inner_coordinates]
  congr 1
  rw [fourier_neg]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end EulerLean.Patch.WienerRadialProjection
