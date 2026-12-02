import EulerLean.Patch.RadialNormalRemainder

/-!
# Actual full radial-normal remainder: both tame difference terms

Source PDF p.84, (7.16), before composing with the selected low-mode chart.
This uses the SAME literal transverse and normal-remainder arrays from
RadialNormalRemainder. Their output differences and every product are
proved genuinely weighted summable BEFORE norms are compared.

The transverse difference has zero-order bound33*|epsilon|*A^2*D1 and
first-order bound |epsilon|*A^2*D2+32*|epsilon|*A^2*(S1*D2+S2*D1), with
A=2*exp(rho)+1. Actual normal-quotient differences supply the crucial
zero-order bound5*D1, avoiding a second derivative on that product factor.
Genuine convolution subtraction and both first-order product terms give
the full normal-product difference bound256*|epsilon|*A^2*(S1*D2+S2*D1).

The actual radial nonlinear velocity and epsilon times the quotient
remainder give the final coefficient bound
512*|epsilon|*A^2*(S1*D2+S2*D1). Only E1f,E1g<=1 / 2 and actual W(rho,2)
summability are used; no second-order smallness or desired remainder
estimate is assumed. The real physical reconstruction is a separate
fixed-graph identity. Low-mode/area chart reduction and contour evolution
are not asserted here; real-part projections are physical real-linear.
-/

noncomputable section
namespace EulerLean.Patch.RadialNormalRemainderDifference
open CircularMultiplier WienerConvolution WienerLogDifference WienerLogSeries
open WienerNormalRemainder RegularLogRemainderVelocity RadialNormalRemainder

theorem product_difference_numeric {a b c d D E M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 ≤ M) (hs : a+b ≤ 1) :
    ((4*c)*(33*M*D)+(2*a)*(M*E+32*M*((a+b)*E+(c+d)*D)))+
      ((E+16*(a+b)*E+4*(c+d)*D)*(5*M*b)+(5*D)*(7*M*d)) ≤
        256*M*((a+b)*E+(c+d)*D) := by
  have hS : 0 ≤ a+b := add_nonneg ha hb
  have hR : 0 ≤ c+d := add_nonneg hc hd
  have hsq := mul_le_mul_of_nonneg_right hs hS
  have hsr := mul_le_mul_of_nonneg_right hs hR
  have hCE : 2*a+5*b+(64*a+80*b)*(a+b) ≤ 85*(a+b) := by
    nlinarith only [hsq,ha,mul_nonneg ha hS]
  have hCD : 132*c+35*d+(64*a+20*b)*(c+d) ≤ 196*(c+d) := by
    nlinarith only [hsr,hd,mul_nonneg hb hR]
  calc
    _ = M*((2*a+5*b+(64*a+80*b)*(a+b))*E+
        (132*c+35*d+(64*a+20*b)*(c+d))*D) := by ring
    _ ≤ M*((85*(a+b))*E+(196*(c+d))*D) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hCE hE)
        (mul_le_mul_of_nonneg_right hCD hD)) hM
    _ ≤ _ := by
      have hSE := mul_nonneg hS hE
      have hRD := mul_nonneg hR hD
      have hMSE := mul_nonneg hM hSE
      have hMRD := mul_nonneg hM hRD
      nlinarith only [hMSE,hMRD]


theorem linear_tangential_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ} (hk : k ≤ 1) (ε : ℝ)
    {f g : ℤ → ℂ} (hf : Summable (fun m => weight ρ k m * ‖f m‖))
    (hg : Summable (fun m => weight ρ k m * ‖g m‖)) :
    Summable (fun m => weight ρ k m * ‖(CircularLinearVelocityCoefficients.tangential ε f-
      CircularLinearVelocityCoefficients.tangential ε g) m‖) ∧
      wienerNorm ρ k (CircularLinearVelocityCoefficients.tangential ε f-
        CircularLinearVelocityCoefficients.tangential ε g) ≤ |ε| *phase ρ^2*wienerNorm ρ k (f - g) := by
  rw [CircularLinearVelocityCoefficients.tangential_sub]
  exact linear_tangential_bound hρ hk ε (weighted_sub _ (fun m => (weight_pos ρ k m).le) f g hf hg)

theorem transverse_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) (ε : ℝ) :
    Summable (fun m => weight ρ 0 m * ‖(transverse ε f - transverse ε g) m‖) ∧
      Summable (fun m => weight ρ 1 m * ‖(transverse ε f - transverse ε g) m‖) ∧
      wienerNorm ρ 0 (transverse ε f - transverse ε g) ≤
        33* |ε| *phase ρ^2*wienerNorm ρ 1 (f - g) ∧
      wienerNorm ρ 1 (transverse ε f - transverse ε g) ≤
        |ε| *phase ρ^2*wienerNorm ρ 2 (f - g)+32* |ε| *phase ρ^2*
          ((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
            (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hg1 := (summable_lower (k := 1) hg).1
  have hf0 := (summable_lower (k := 0) hf1).1
  have hg0 := (summable_lower (k := 0) hg1).1
  have hd2 := weighted_sub _ (fun m => (weight_pos ρ 2 m).le) f g hf hg
  have hd1 := summable_lower (k := 1) hd2
  have hd0 := summable_lower (k := 0) hd1.1
  have hL0 := linear_tangential_difference hρ (by norm_num : 0 ≤ 1) ε hf0 hg0
  have hL1 := linear_tangential_difference hρ (by norm_num : 1 ≤ 1) ε hf1 hg1
  have hVf := velocity_bounds hρ hf hfs ε
  have hVg := velocity_bounds hρ hg hgs ε
  have hVD := RegularLogRemainderDifference.velocity_difference hρ hf hg hfs hgs ε
  have hT0 := WienerTangentialProjection.weighted_difference hρ 0 hVf.1 hVg.1
  have hT1 := WienerTangentialProjection.weighted_difference hρ 1 hVf.2.1 hVg.2.1
  have hP := phase_one_le ρ
  have hP2 : phase ρ ≤ phase ρ^2 := by nlinarith
  have hE0 : Real.exp ρ ≤ phase ρ^2 := (phase_exp_le ρ).trans hP2
  have hE1 : 2*Real.exp ρ ≤ phase ρ^2 := by unfold phase at *; nlinarith only [hP2]
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hS1 := add_nonneg (hN ρ 1 f) (hN ρ 1 g)
  have hS2 := add_nonneg (hN ρ 2 f) (hN ρ 2 g)
  have hD1 := hN ρ 1 (f - g)
  have hD2 := hN ρ 2 (f - g)
  have hT0b : wienerNorm ρ 0 (WienerTangentialProjection.tangential (velocityCoefficients ε f)-
      WienerTangentialProjection.tangential (velocityCoefficients ε g)) ≤
      32* |ε| *phase ρ^2*(wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 1 (f - g) := by
    have hh := hT0.2.trans (mul_le_mul_of_nonneg_left hVD.2.2.1 (by positivity))
    norm_num only [pow_zero,one_mul] at hh
    have he := mul_le_mul_of_nonneg_right hE0 (by positivity :
      0 ≤ 32* |ε| *(wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 1 (f - g))
    exact (hh.trans he).trans_eq (by ring)
  have hT1b : wienerNorm ρ 1 (WienerTangentialProjection.tangential (velocityCoefficients ε f)-
      WienerTangentialProjection.tangential (velocityCoefficients ε g)) ≤
      32* |ε| *phase ρ^2*((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
        (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
    have hh := hT1.2.trans (mul_le_mul_of_nonneg_left hVD.2.2.2 (by positivity))
    norm_num only [pow_one] at hh
    have he := mul_le_mul_of_nonneg_right hE1 (by positivity :
      0 ≤ 32* |ε| *((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
        (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)))
    exact (hh.trans he).trans_eq (by ring)
  have hA0 := weighted_add (weight ρ 0) (fun m => (weight_pos ρ 0 m).le) _ _ hL0.1 hT0.1
  have hA1 := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hL1.1 hT1.1
  have he : transverse ε f - transverse ε g =
      (CircularLinearVelocityCoefficients.tangential ε f-CircularLinearVelocityCoefficients.tangential ε g)+
        (WienerTangentialProjection.tangential (velocityCoefficients ε f)-
          WienerTangentialProjection.tangential (velocityCoefficients ε g)) := by
    unfold transverse
    abel
  rw [he]
  refine ⟨hA0.1,hA1.1,?_,?_⟩
  · have hb : wienerNorm ρ 0 ((CircularLinearVelocityCoefficients.tangential ε f-
        CircularLinearVelocityCoefficients.tangential ε g)+(WienerTangentialProjection.tangential (velocityCoefficients ε f)-
        WienerTangentialProjection.tangential (velocityCoefficients ε g))) ≤
        |ε| *phase ρ^2*wienerNorm ρ 0 (f - g)+32* |ε| *phase ρ^2*
          (wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 1 (f - g) :=
      hA0.2.trans (add_le_add hL0.2 hT0b)
    have hSmall : wienerNorm ρ 1 f+wienerNorm ρ 1 g ≤ 1 := by linarith only [hfs,hgs]
    nlinarith only [hb,mul_le_mul_of_nonneg_left hd0.2 (by positivity : 0 ≤ |ε| *phase ρ^2),
      mul_le_mul_of_nonneg_right hSmall (by positivity : 0 ≤ 32* |ε| *phase ρ^2*wienerNorm ρ 1 (f - g))]
  · have hb := hA1.2.trans (add_le_add hL1.2 hT1b)
    exact hb.trans (add_le_add
      (mul_le_mul_of_nonneg_left hd1.2 (by positivity : 0 ≤ |ε| *phase ρ^2)) le_rfl)


theorem normal_product_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖(convolution (NormalQuotientCoefficients.full f) (transverse ε f)-
      convolution (NormalQuotientCoefficients.full g) (transverse ε g)) m‖) ∧
      wienerNorm ρ 1 (convolution (NormalQuotientCoefficients.full f) (transverse ε f)-
        convolution (NormalQuotientCoefficients.full g) (transverse ε g)) ≤
        256* |ε| *phase ρ^2*((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
          (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hg1 := (summable_lower (k := 1) hg).1
  have hSf := NormalQuotientCoefficients.full_weighted_bounds hρ hf hfs
  have hSg := NormalQuotientCoefficients.full_weighted_bounds hρ hg hgs
  have hTf := transverse_bounds hρ hf hfs ε
  have hTg := transverse_bounds hρ hg hgs ε
  have hSD0 := NormalQuotientZeroDifference.full_zero_difference hρ hf1 hg1 hfs hgs
  have hSD1 := NormalQuotientCoefficients.full_tame_difference hρ hf hg hfs hgs
  have hTD := transverse_difference hρ hf hg hfs hgs ε
  have hl := one_angle_weight_laws hρ
  have hP := product_difference_bounds (weight ρ 0) (weight ρ 1) hl.1 (order_step ρ 0) hl.2.2.1 hl.2.2.2
    (NormalQuotientCoefficients.full f) (NormalQuotientCoefficients.full g) (transverse ε f) (transverse ε g)
    hSf.1 hSf.2.1 hSg.1 hSg.2.1 hTf.1 hTf.2.1 hTg.1 hTg.2.1
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hS1 := add_nonneg (hN ρ 1 f) (hN ρ 1 g)
  have hS2 := add_nonneg (hN ρ 2 f) (hN ρ 2 g)
  have hD1 := hN ρ 1 (f - g)
  have hD2 := hN ρ 2 (f - g)
  have hb : wienerNorm ρ 1 (convolution (NormalQuotientCoefficients.full f) (transverse ε f)-
      convolution (NormalQuotientCoefficients.full g) (transverse ε g)) ≤
      (wienerNorm ρ 1 (NormalQuotientCoefficients.full f)*wienerNorm ρ 0 (transverse ε f - transverse ε g)+
        wienerNorm ρ 0 (NormalQuotientCoefficients.full f)*wienerNorm ρ 1 (transverse ε f - transverse ε g))+
      (wienerNorm ρ 1 (NormalQuotientCoefficients.full f - NormalQuotientCoefficients.full g)*wienerNorm ρ 0 (transverse ε g)+
        wienerNorm ρ 0 (NormalQuotientCoefficients.full f - NormalQuotientCoefficients.full g)*wienerNorm ρ 1 (transverse ε g)) := hP.2.2.2
  have hbnum := hb.trans (add_le_add
    (add_le_add (mul_le_mul hSf.2.2.2 hTD.2.2.1 (hN ρ 0 _) (by exact mul_nonneg (by norm_num) (hN ρ 2 f) : 0 ≤ 4*wienerNorm ρ 2 f))
      (mul_le_mul hSf.2.2.1 hTD.2.2.2 (hN ρ 1 _) (by exact mul_nonneg (by norm_num) (hN ρ 1 f) : 0 ≤ 2*wienerNorm ρ 1 f)))
    (add_le_add (mul_le_mul hSD1.2 hTg.2.2.1 (hN ρ 0 _) (by positivity :
        0 ≤ wienerNorm ρ 2 (f - g)+16*(wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
          4*(wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)))
      (mul_le_mul hSD0.2.2 hTg.2.2.2 (hN ρ 1 _) (by positivity : 0 ≤ 5*wienerNorm ρ 1 (f - g)))))
  have hn := product_difference_numeric (hN ρ 1 f) (hN ρ 1 g) (hN ρ 2 f) (hN ρ 2 g)
    hD1 hD2 (by positivity : 0 ≤ |ε| *phase ρ^2) (by linarith only [hfs,hgs])
  refine ⟨hP.2.1, ?_⟩
  nlinarith only [hbnum,hn]

theorem weighted_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖(RadialNormalRemainder.coefficients ε f-
      RadialNormalRemainder.coefficients ε g) m‖) ∧
      wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g) ≤
        512* |ε| *phase ρ^2*((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
          (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hS1 := add_nonneg (hN ρ 1 f) (hN ρ 1 g)
  have hS2 := add_nonneg (hN ρ 2 f) (hN ρ 2 g)
  have hD1 := hN ρ 1 (f - g)
  have hD2 := hN ρ 2 (f - g)
  have hZ : 0 ≤ (wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
      (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g) := by positivity
  have hA := phase_one_le ρ
  have hA2 : 1 ≤ phase ρ^2 := by nlinarith
  have hE : 2*Real.exp ρ ≤ phase ρ^2 := by unfold phase at *; nlinarith only [hA2]
  have hVD := RegularLogRemainderDifference.velocity_difference hρ hf hg hfs hgs ε
  have hRD := WienerRadialProjection.radial_weighted hρ 1 hVD.2.1
  rw [← WienerTangentialProjection.radial_sub] at hRD
  have hRb : wienerNorm ρ 1 (WienerRadialProjection.radial (velocityCoefficients ε f)-
      WienerRadialProjection.radial (velocityCoefficients ε g)) ≤ 32* |ε| *phase ρ^2*
      ((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
        (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
    have hb := hRD.2.trans (mul_le_mul_of_nonneg_left hVD.2.2.2 (by positivity))
    norm_num only [pow_one] at hb
    have hc := mul_le_mul_of_nonneg_right hE (by positivity :
      0 ≤ 32* |ε| *((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
        (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)))
    exact (hb.trans hc).trans_eq (by ring)
  have hPD := normal_product_difference hρ hf hg hfs hgs ε
  have hQD := NormalQuotientCoefficients.tame_difference hρ hf hg hfs hgs
  have hC := weighted_smul ρ 1 (ε:ℂ) hQD.1
  have hCb : wienerNorm ρ 1 ((ε:ℂ) • (NormalQuotientCoefficients.remainder f-
      NormalQuotientCoefficients.remainder g)) ≤ 16* |ε| *phase ρ^2*
      ((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
        (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
    rw [hC.2,Complex.norm_real,Real.norm_eq_abs]
    have hb := mul_le_mul_of_nonneg_left hQD.2 (abs_nonneg ε)
    have hc := mul_le_mul_of_nonneg_right hA2 (by positivity :
      0 ≤ 16* |ε| *((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
        (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)))
    nlinarith only [hb,hc,mul_nonneg (abs_nonneg ε) (mul_nonneg hS2 hD1)]
  have he : RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g =
      (WienerRadialProjection.radial (velocityCoefficients ε f)-WienerRadialProjection.radial (velocityCoefficients ε g))-
      (convolution (NormalQuotientCoefficients.full f) (transverse ε f)-convolution (NormalQuotientCoefficients.full g) (transverse ε g))-
      (ε:ℂ) • (NormalQuotientCoefficients.remainder f - NormalQuotientCoefficients.remainder g) := by
    unfold RadialNormalRemainder.coefficients
    module
  have hB := weighted_sub_bound ρ 1 hRD.1 hPD.1
  have hB' := weighted_sub_bound ρ 1 hB.1 hC.1
  rw [he]
  refine ⟨hB'.1,?_⟩
  have hb := hB'.2.trans (add_le_add hB.2 le_rfl)
  have hbound := hb.trans (add_le_add (add_le_add hRb hPD.2) hCb)
  nlinarith only [hbound,mul_nonneg (abs_nonneg ε) (mul_nonneg (sq_nonneg (phase ρ)) hZ)]

end EulerLean.Patch.RadialNormalRemainderDifference
