/-
Actual coefficient assembly and one-derivative-loss bound for the full physical
normal remainder, source PDF84 equation(7.16), before low-mode chart reduction.
Each infinite sum is proved summable before comparison. Only E1<=1/2, no E2
smallness. Reconstruction as the literal physical remainder is proved separately.
The projection is real linear, with no complex-holomorphic assertion.
-/
import EulerLean.Patch.CircularLinearVelocityCoefficients
import EulerLean.Patch.NormalQuotientZeroDifference
import EulerLean.Patch.RegularLogRemainderDifference
import EulerLean.Patch.WienerTangentialProjection
import EulerLean.Patch.RadialSelfNormalExpansion

noncomputable section
namespace EulerLean.Patch.RadialNormalRemainder
open CircularMultiplier WienerConvolution WienerLogDifference WienerLogSeries
open WienerNormalRemainder RegularLogRemainderVelocity WienerRadialProjection

-- These literal coefficients reconstruct the physical normal remainder.
def transverse (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  CircularLinearVelocityCoefficients.tangential ε f +
    WienerTangentialProjection.tangential (velocityCoefficients ε f)
def coefficients (ε : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  radial (velocityCoefficients ε f) -
    convolution (NormalQuotientCoefficients.full f) (transverse ε f) -
      (ε : ℂ) • NormalQuotientCoefficients.remainder f

def phase (ρ : ℝ) : ℝ := 2 * Real.exp ρ + 1

theorem phase_one_le (ρ : ℝ) : 1 ≤ phase ρ := by
  unfold phase
  linarith only [Real.exp_pos ρ]

theorem phase_exp_le (ρ : ℝ) : Real.exp ρ ≤ phase ρ := by
  unfold phase
  linarith only [Real.exp_pos ρ]

theorem weighted_smul (ρ : ℝ) (k : ℕ) (c : ℂ) {F : ℤ → ℂ}
    (hF : Summable (fun m => weight ρ k m * ‖F m‖)) :
    Summable (fun m => weight ρ k m * ‖(c • F) m‖) ∧
      wienerNorm ρ k (c • F) = ‖c‖ * wienerNorm ρ k F := by
  refine ⟨?_, ?_⟩
  · apply (hF.mul_left ‖c‖).congr
    intro m
    simp only [Pi.smul_apply, norm_smul]
    ring
  · simpa only [Pi.smul_apply, smul_eq_mul, coefficientNorm, wienerNorm] using
      coefficientNorm_const_mul (weight ρ k) c F

theorem weighted_sub_bound (ρ : ℝ) (k : ℕ) {F G : ℤ → ℂ}
    (hF : Summable (fun m => weight ρ k m * ‖F m‖))
    (hG : Summable (fun m => weight ρ k m * ‖G m‖)) :
    Summable (fun m => weight ρ k m * ‖(F - G) m‖) ∧
      wienerNorm ρ k (F - G) ≤ wienerNorm ρ k F + wienerNorm ρ k G := by
  have h := weighted_smul ρ k (-1 : ℂ) hG
  have ha := weighted_add (weight ρ k) (fun m => (weight_pos ρ k m).le) F ((-1 : ℂ) • G) hF h.1
  have hb : wienerNorm ρ k (F + (-1 : ℂ) • G) ≤ wienerNorm ρ k F + wienerNorm ρ k G := by
    change coefficientNorm (weight ρ k) (F + (-1 : ℂ) • G) ≤ _
    exact ha.2.trans_eq (by
      change wienerNorm ρ k F + wienerNorm ρ k ((-1 : ℂ) • G) = _
      rw [h.2]; simp)
  constructor
  · simpa only [neg_one_smul, sub_eq_add_neg] using ha.1
  · simpa only [neg_one_smul, sub_eq_add_neg] using hb

theorem linear_tangential_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ} (hk : k ≤ 1)
    (ε : ℝ) {f : ℤ → ℂ} (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖CircularLinearVelocityCoefficients.tangential ε f m‖) ∧
      wienerNorm ρ k (CircularLinearVelocityCoefficients.tangential ε f) ≤
        |ε| * phase ρ ^ 2 * wienerNorm ρ k f := by
  have h := CircularLinearVelocityCoefficients.tangential_weighted hρ k ε hf
  refine ⟨h.1, h.2.trans ?_⟩
  have he : (2 : ℝ)^k * Real.exp ρ ≤ 2 * Real.exp ρ := by
    have hh : (2 : ℝ)^k ≤ 2 := by
      interval_cases k <;> norm_num
    exact mul_le_mul_of_nonneg_right hh (Real.exp_pos ρ).le
  have hA : 0 ≤ (2 : ℝ)^k * Real.exp ρ := by positivity
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg ρ k f
  have hP := phase_one_le ρ
  have hbound : (2 : ℝ)^k * Real.exp ρ * ((2 : ℝ)^k * Real.exp ρ + 1) ≤ phase ρ ^ 2 := by
    calc
      _ ≤ phase ρ * phase ρ := mul_le_mul (by unfold phase; linarith only [he])
        (by unfold phase; linarith only [he]) (by linarith) (by linarith)
      _ = _ := by ring
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbound (abs_nonneg ε)) hN]

theorem transverse_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2) (ε : ℝ) :
    Summable (fun m => weight ρ 0 m * ‖transverse ε f m‖) ∧
      Summable (fun m => weight ρ 1 m * ‖transverse ε f m‖) ∧
      wienerNorm ρ 0 (transverse ε f) ≤ 5 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f ∧
      wienerNorm ρ 1 (transverse ε f) ≤ 7 * |ε| * phase ρ ^ 2 * wienerNorm ρ 2 f := by
  have hf1 := summable_lower (k := 1) hf
  have hf0 := summable_lower (k := 0) hf1.1
  have hL0 := linear_tangential_bound hρ (by norm_num : 0 ≤ 1) ε hf0.1
  have hL1 := linear_tangential_bound hρ (by norm_num : 1 ≤ 1) ε hf1.1
  have hV := velocity_bounds hρ hf hs ε
  have hT0 := WienerTangentialProjection.weighted_bound hρ 0 hV.1
  have hT1 := WienerTangentialProjection.weighted_bound hρ 1 hV.2.1
  have hS0 := weighted_add (weight ρ 0) (fun m => (weight_pos ρ 0 m).le) _ _ hL0.1 hT0.1
  have hS1 := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hL1.1 hT1.1
  have hP := phase_one_le ρ
  have hE := phase_exp_le ρ
  have hA : 0 ≤ phase ρ := by linarith
  have hA2 : phase ρ ≤ phase ρ ^ 2 := by nlinarith
  have hE1 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 f
  have hE2 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 2 f
  have hT0b : wienerNorm ρ 0 (WienerTangentialProjection.tangential (velocityCoefficients ε f)) ≤
      4 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f := by
    have hb := hT0.2.trans (mul_le_mul_of_nonneg_left hV.2.2.1 (by positivity))
    norm_num only [pow_zero, one_mul] at hb
    have hx : wienerNorm ρ 1 f ^ 2 ≤ (1/2 : ℝ) * wienerNorm ρ 1 f := by nlinarith only [hs, hE1]
    calc
      _ ≤ Real.exp ρ * (8 * |ε| * wienerNorm ρ 1 f ^ 2) := hb
      _ ≤ phase ρ ^ 2 * (8 * |ε| * ((1/2 : ℝ) * wienerNorm ρ 1 f)) :=
        mul_le_mul (hE.trans hA2) (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hT1b : wienerNorm ρ 1 (WienerTangentialProjection.tangential (velocityCoefficients ε f)) ≤
      6 * |ε| * phase ρ ^ 2 * wienerNorm ρ 2 f := by
    have hb := hT1.2.trans (mul_le_mul_of_nonneg_left hV.2.2.2 (by positivity))
    norm_num only [pow_one] at hb
    have he : 2 * Real.exp ρ ≤ phase ρ ^ 2 := by unfold phase at *; nlinarith only [hA2]
    have hx : wienerNorm ρ 1 f * wienerNorm ρ 2 f ≤ (1/2 : ℝ) * wienerNorm ρ 2 f :=
      mul_le_mul_of_nonneg_right hs hE2
    calc
      _ ≤ (2 * Real.exp ρ) * (12 * |ε| * wienerNorm ρ 1 f * wienerNorm ρ 2 f) := hb
      _ ≤ phase ρ ^ 2 * (12 * |ε| * ((1/2 : ℝ) * wienerNorm ρ 2 f)) := by
        apply mul_le_mul he _ (by positivity) (sq_nonneg _)
        nlinarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 12 * |ε|)]
      _ = _ := by ring
  refine ⟨hS0.1, hS1.1, ?_, ?_⟩
  · exact (hS0.2.trans (add_le_add (hL0.2.trans
      (mul_le_mul_of_nonneg_left hf0.2 (by positivity))) hT0b)).trans_eq (by ring)
  · exact (hS1.2.trans (add_le_add (hL1.2.trans
      (mul_le_mul_of_nonneg_left hf1.2 (by positivity))) hT1b)).trans_eq (by ring)


theorem weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1/2) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖coefficients ε f m‖) ∧
      wienerNorm ρ 1 (coefficients ε f) ≤
        64 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have hf1 := summable_lower (k := 1) hf
  have hf0 := summable_lower (k := 0) hf1.1
  have hV := velocity_bounds hρ hf hs ε
  have hR := radial_weighted hρ 1 hV.2.1
  have hS := NormalQuotientCoefficients.full_weighted_bounds hρ hf hs
  have hT := transverse_bounds hρ hf hs ε
  have hQ := NormalQuotientCoefficients.weighted_bounds hρ hf (hf0.2.trans hs)
  have hC := weighted_smul ρ 1 (ε : ℂ) hQ.2.1
  have hP := wiener_one_convolution hρ (NormalQuotientCoefficients.full f) (transverse ε f) hS.2.1 hT.2.1
  have hB := weighted_sub_bound ρ 1 hR.1 hP.1
  have hB' := weighted_sub_bound ρ 1 hB.1 hC.1
  have hE1 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 f
  have hE2 := RegularLogRemainderDifference.wienerNorm_nonneg ρ 2 f
  have hA := phase_one_le ρ
  have hA2 : 1 ≤ phase ρ ^ 2 := by nlinarith
  have he : 2 * Real.exp ρ ≤ phase ρ ^ 2 := by unfold phase at *; nlinarith only [hA2]
  have hRb : wienerNorm ρ 1 (radial (velocityCoefficients ε f)) ≤
      12 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
    have hb := hR.2.trans (mul_le_mul_of_nonneg_left hV.2.2.2 (by positivity))
    norm_num only [pow_one] at hb
    have hh := mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ 12 * |ε| * wienerNorm ρ 1 f * wienerNorm ρ 2 f)
    exact hb.trans (by nlinarith only [hh])
  have hPb : wienerNorm ρ 1 (convolution (NormalQuotientCoefficients.full f) (transverse ε f)) ≤
      34 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
    have h10 := mul_le_mul hS.2.2.2 hT.2.2.1
      (RegularLogRemainderDifference.wienerNorm_nonneg ρ 0 _) (by positivity : 0 ≤ 4 * wienerNorm ρ 2 f)
    have h01 := mul_le_mul hS.2.2.1 hT.2.2.2
      (RegularLogRemainderDifference.wienerNorm_nonneg ρ 1 _) (by positivity : 0 ≤ 2 * wienerNorm ρ 1 f)
    exact (hP.2.trans (add_le_add h10 h01)).trans_eq (by ring)
  have hCb : wienerNorm ρ 1 ((ε : ℂ) • NormalQuotientCoefficients.remainder f) ≤
      6 * |ε| * phase ρ ^ 2 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
    rw [hC.2, Complex.norm_real, Real.norm_eq_abs]
    have hb := mul_le_mul_of_nonneg_left hQ.2.2.2 (abs_nonneg ε)
    have hc := mul_le_mul_of_nonneg_right hA2
      (by positivity : 0 ≤ 6 * |ε| * wienerNorm ρ 1 f * wienerNorm ρ 2 f)
    nlinarith only [hb, hc]
  refine ⟨hB'.1, ?_⟩
  have hb : wienerNorm ρ 1 (coefficients ε f) ≤
      wienerNorm ρ 1 (radial (velocityCoefficients ε f)) +
        wienerNorm ρ 1 (convolution (NormalQuotientCoefficients.full f) (transverse ε f)) +
          wienerNorm ρ 1 ((ε : ℂ) • NormalQuotientCoefficients.remainder f) :=
    hB'.2.trans (add_le_add hB.2 le_rfl)
  exact (hb.trans (add_le_add (add_le_add hRb hPb) hCb)).trans (by
    nlinarith only [mul_nonneg (abs_nonneg ε)
      (mul_nonneg (sq_nonneg (phase ρ)) (mul_nonneg hE1 hE2))])

end EulerLean.Patch.RadialNormalRemainder
