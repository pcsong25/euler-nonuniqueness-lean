import EulerLean.Patch.RegularLogRemainderVelocity

/-!
# Both derivative-loss terms for the actual regular-log velocity difference

Source PDF p.84, (7.16), restricted to the regular-log contribution. The
SAME literal arrays `linear`, `remainder`, `tangent`, `nonlinearArray` and
`velocityCoefficients` from `RegularLogRemainderVelocity` are used. There is
one common real circulation epsilon for both graphs.

Actual coefficient linearity gives the L and B differences. Genuine
weighted logarithmic-series subtraction gives
`DeltaR0 <= 2 S1 D1` and `DeltaR1 <= 2 S1 D2 + 4 S2 D1`, where
`Sj = ||f||_(rho,j) + ||g||_(rho,j)` and `Dj = ||f - g||_(rho,j)`.
Every component difference and convolution difference is proved weighted
summable BEFORE its norm bound. Product subtraction then gives the actual
two-angle nonlinear difference bounds `5 S1 D1` and
`9 (S1 D2 + S2 D1)`.

The exact row subtraction and physical normalization -epsilon/pi yield
genuine output summability and the uniform bounds
`32 |epsilon| S1 D1` and `32 |epsilon| (S1 D2 + S2 D1)`.
Only the two first-order graph norms are <=1 / 2; second-order norms are
finite without any smallness assumption. The separate integral module
identifies these same coefficients with the literal three-term velocity.
Normal projection, low-mode/area chart composition, full N_rad, contour
Frechet differentiability and contour evolution are separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.RegularLogRemainderDifference
open CircularMultiplier WienerConvolution WienerDividedDifference WienerDividedDifferenceFunctions
open WienerLogDifference FourierAngularDerivative RegularLogRemainderVelocity
local notation "P" => ℤ × ℤ

theorem wienerNorm_nonneg (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ) : 0 ≤ wienerNorm ρ k f :=
  tsum_nonneg (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _))

theorem plus_sub (f g : ℤ → ℂ) : plusCoefficients f - plusCoefficients g = plusCoefficients (f - g) := by
  funext p
  simp only [plusCoefficients, Pi.sub_apply]
  split_ifs <;> ring

theorem minus_sub (f g : ℤ → ℂ) : minusCoefficients f - minusCoefficients g = minusCoefficients (f - g) := by
  funext p
  exact congrFun (plus_sub (reflection f) (reflection g)) (-p)

theorem linear_sub (f g : ℤ → ℂ) : linear f - linear g = linear (f - g) := by
  rw [linear, linear, linear, ← plus_sub, ← minus_sub]
  module

theorem tangent_sub (f g : ℤ → ℂ) : tangent f - tangent g = tangent (f - g) := by
  funext p
  simp only [tangent, secondAxis, tangentCoefficients, derivativeCoefficients, Pi.sub_apply]
  ring

theorem linear_difference (ρ : ℝ) (k : ℕ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k + 1) m * ‖f m‖))
    (hg : Summable (fun m => weight ρ (k + 1) m * ‖g m‖)) :
    Summable (fun p => pairWeight ρ k p * ‖(linear f - linear g) p‖) ∧
      pairWienerNorm ρ k (linear f - linear g) ≤ wienerNorm ρ (k + 1) (f - g) := by
  rw [linear_sub]
  exact linear_bound ρ k (weighted_sub _ (fun m => (weight_pos ρ (k + 1) m).le) f g hf hg)

theorem tangent_difference (ρ : ℝ) (k : ℕ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k + 1) m * ‖f m‖))
    (hg : Summable (fun m => weight ρ (k + 1) m * ‖g m‖)) :
    Summable (fun p => pairWeight ρ k p * ‖(tangent f - tangent g) p‖) ∧
      pairWienerNorm ρ k (tangent f - tangent g) ≤ wienerNorm ρ (k + 1) (f - g) := by
  rw [tangent_sub]
  exact tangent_bound ρ k (weighted_sub _ (fun m => (weight_pos ρ (k + 1) m).le) f g hf hg)

theorem log_difference_of_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : P → ℂ}
    (hF : Summable (fun p => pairWeight ρ 1 p * ‖F p‖))
    (hG : Summable (fun p => pairWeight ρ 1 p * ‖G p‖))
    {a b c d D E : ℝ}
    (ha : pairWienerNorm ρ 0 F ≤ a) (hb : pairWienerNorm ρ 0 G ≤ b)
    (hc : pairWienerNorm ρ 1 F ≤ c) (hd : pairWienerNorm ρ 1 G ≤ d)
    (hD : pairWienerNorm ρ 0 (F - G) ≤ D) (hE : pairWienerNorm ρ 1 (F - G) ≤ E)
    (has : a ≤ 1 / 2) (hbs : b ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖(logRemainder F-logRemainder G) p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖(logRemainder F-logRemainder G) p‖) ∧
      pairWienerNorm ρ 0 (logRemainder F-logRemainder G) ≤ 2*(a+b)*D ∧
      pairWienerNorm ρ 1 (logRemainder F-logRemainder G) ≤ 2*(a+b)*E+4*(c+d)*D := by
  have h := pair_log_remainder_difference hρ F G hF hG (ha.trans has) (hb.trans hbs)
  have ha0 := (pairNorm_nonneg ρ 0 F).trans ha
  have hb0 := (pairNorm_nonneg ρ 0 G).trans hb
  have hc0 := (pairNorm_nonneg ρ 1 F).trans hc
  have hd0 := (pairNorm_nonneg ρ 1 G).trans hd
  have hD0 := (pairNorm_nonneg ρ 0 (F - G)).trans hD
  have hE0 := (pairNorm_nonneg ρ 1 (F - G)).trans hE
  refine ⟨h.1, h.2.1, h.2.2.1.trans ?_, h.2.2.2.trans ?_⟩ <;> gcongr <;> exact pairNorm_nonneg _ _ _

theorem remainder_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖(remainder f-remainder g) p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖(remainder f-remainder g) p‖) ∧
      pairWienerNorm ρ 0 (remainder f-remainder g) ≤
        2*(wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 1 (f - g) ∧
      pairWienerNorm ρ 1 (remainder f-remainder g) ≤
        2*(wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
          4*(wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g) := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hg1 := (WienerNormalRemainder.summable_lower (k := 1) hg).1
  have hdiff2 := weighted_sub _ (fun m => (weight_pos ρ 2 m).le) f g hf hg
  have hdiff1 := (WienerNormalRemainder.summable_lower (k := 1) hdiff2).1
  have hplus (k : ℕ) (hs : Summable (fun m => weight ρ (k + 1) m * ‖(f - g) m‖)) :
      pairWienerNorm ρ k (plusCoefficients f-plusCoefficients g) ≤ wienerNorm ρ (k + 1) (f - g) := by
    rw [plus_sub]; exact (plus_bound ρ k (f - g) hs).2
  have hminus (k : ℕ) (hs : Summable (fun m => weight ρ (k + 1) m * ‖(f - g) m‖)) :
      pairWienerNorm ρ k (minusCoefficients f-minusCoefficients g) ≤ wienerNorm ρ (k + 1) (f - g) := by
    rw [minus_sub]; exact (minus_bound ρ k (f - g) hs).2
  have hP := log_difference_of_bounds hρ (plus_bound ρ 1 f hf).1 (plus_bound ρ 1 g hg).1
    (plus_bound ρ 0 f hf1).2 (plus_bound ρ 0 g hg1).2
    (plus_bound ρ 1 f hf).2 (plus_bound ρ 1 g hg).2 (hplus 0 hdiff1) (hplus 1 hdiff2) hfs hgs
  have hM := log_difference_of_bounds hρ (minus_bound ρ 1 f hf).1 (minus_bound ρ 1 g hg).1
    (minus_bound ρ 0 f hf1).2 (minus_bound ρ 0 g hg1).2
    (minus_bound ρ 1 f hf).2 (minus_bound ρ 1 g hg).2 (hminus 0 hdiff1) (hminus 1 hdiff2) hfs hgs
  have he : remainder f-remainder g = (1 / 2 : ℂ) •
      ((logRemainder (plusCoefficients f)-logRemainder (plusCoefficients g))+
        (logRemainder (minusCoefficients f)-logRemainder (minusCoefficients g))) := by
    unfold remainder
    module
  rw [he]
  have h0 := half_pair_bound ρ 0 hP.1 hM.1 hP.2.2.1 hM.2.2.1
  have h1 := half_pair_bound ρ 1 hP.2.1 hM.2.1 hP.2.2.2 hM.2.2.2
  exact ⟨h0.1,h1.1,h0.2,h1.2⟩


theorem product_difference_of_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (F G Q Z : P → ℂ)
    (hF0 : Summable (fun p => pairWeight ρ 0 p * ‖F p‖))
    (hF1 : Summable (fun p => pairWeight ρ 1 p * ‖F p‖))
    (hG0 : Summable (fun p => pairWeight ρ 0 p * ‖G p‖))
    (hG1 : Summable (fun p => pairWeight ρ 1 p * ‖G p‖))
    (hQ0 : Summable (fun p => pairWeight ρ 0 p * ‖Q p‖))
    (hQ1 : Summable (fun p => pairWeight ρ 1 p * ‖Q p‖))
    (hZ0 : Summable (fun p => pairWeight ρ 0 p * ‖Z p‖))
    (hZ1 : Summable (fun p => pairWeight ρ 1 p * ‖Z p‖))
    {a b c d D E L N : ℝ}
    (ha : pairWienerNorm ρ 0 F ≤ a) (hc : pairWienerNorm ρ 1 F ≤ c)
    (hb : pairWienerNorm ρ 0 Z ≤ b) (hd : pairWienerNorm ρ 1 Z ≤ d)
    (hD : pairWienerNorm ρ 0 (F - G) ≤ D) (hE : pairWienerNorm ρ 1 (F - G) ≤ E)
    (hL : pairWienerNorm ρ 0 (Q - Z) ≤ L) (hN : pairWienerNorm ρ 1 (Q - Z) ≤ N) :
    Summable (fun p => pairWeight ρ 0 p * ‖(convolution F Q-convolution G Z) p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖(convolution F Q-convolution G Z) p‖) ∧
      pairWienerNorm ρ 0 (convolution F Q-convolution G Z) ≤ a*L+D*b ∧
      pairWienerNorm ρ 1 (convolution F Q-convolution G Z) ≤ (c*L+a*N)+(E*b+D*d) := by
  have hl := pair_weight_laws hρ
  have hdom (p : P) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    simp only [pairWeight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ),abs_nonneg (p.2 : ℝ)])
  have h := product_difference_bounds _ _ hl.1 hdom hl.2.2.1 hl.2.2.2
    F G Q Z hF0 hF1 hG0 hG1 hQ0 hQ1 hZ0 hZ1
  have ha0 := (pairNorm_nonneg ρ 0 F).trans ha
  have hc0 := (pairNorm_nonneg ρ 1 F).trans hc
  have hb0 := (pairNorm_nonneg ρ 0 Z).trans hb
  have hd0 := (pairNorm_nonneg ρ 1 Z).trans hd
  have hD0 := (pairNorm_nonneg ρ 0 (F - G)).trans hD
  have hE0 := (pairNorm_nonneg ρ 1 (F - G)).trans hE
  have hL0 := (pairNorm_nonneg ρ 0 (Q - Z)).trans hL
  have hN0 := (pairNorm_nonneg ρ 1 (Q - Z)).trans hN
  have h0 : pairWienerNorm ρ 0 (convolution F Q-convolution G Z) ≤
      pairWienerNorm ρ 0 F * pairWienerNorm ρ 0 (Q - Z)+
        pairWienerNorm ρ 0 (F - G)*pairWienerNorm ρ 0 Z := h.2.2.1
  have h1 : pairWienerNorm ρ 1 (convolution F Q-convolution G Z) ≤
      (pairWienerNorm ρ 1 F * pairWienerNorm ρ 0 (Q - Z)+
        pairWienerNorm ρ 0 F * pairWienerNorm ρ 1 (Q - Z))+
        (pairWienerNorm ρ 1 (F - G)*pairWienerNorm ρ 0 Z+
          pairWienerNorm ρ 0 (F - G)*pairWienerNorm ρ 1 Z) := h.2.2.2
  refine ⟨h.1,h.2.1,h0.trans ?_,h1.trans ?_⟩ <;>
    gcongr <;> exact pairNorm_nonneg _ _ _

theorem nonlinear_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖(nonlinearArray f-nonlinearArray g) p‖) ∧
      Summable (fun p => pairWeight ρ 1 p * ‖(nonlinearArray f-nonlinearArray g) p‖) ∧
      pairWienerNorm ρ 0 (nonlinearArray f-nonlinearArray g) ≤
        5*(wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 1 (f - g) ∧
      pairWienerNorm ρ 1 (nonlinearArray f-nonlinearArray g) ≤
        9*((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
          (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
  have hf1 := (WienerNormalRemainder.summable_lower (k := 1) hf).1
  have hg1 := (WienerNormalRemainder.summable_lower (k := 1) hg).1
  have hLf0 := linear_bound ρ 0 hf1
  have hLf1 := linear_bound ρ 1 hf
  have hLg0 := linear_bound ρ 0 hg1
  have hLg1 := linear_bound ρ 1 hg
  have hBf0 := tangent_bound ρ 0 hf1
  have hBf1 := tangent_bound ρ 1 hf
  have hBg0 := tangent_bound ρ 0 hg1
  have hBg1 := tangent_bound ρ 1 hg
  have hLD0 := linear_difference ρ 0 hf1 hg1
  have hLD1 := linear_difference ρ 1 hf hg
  have hBD0 := tangent_difference ρ 0 hf1 hg1
  have hBD1 := tangent_difference ρ 1 hf hg
  have hRf := remainder_bounds hρ hf hfs
  have hRg := remainder_bounds hρ hg hgs
  have hRD := remainder_difference hρ hf hg hfs hgs
  have hRf0 : pairWienerNorm ρ 0 (remainder f) ≤ wienerNorm ρ 1 f :=
    hRf.2.2.1.trans (by nlinarith only [hfs,wienerNorm_nonneg ρ 1 f])
  have hRf1 : pairWienerNorm ρ 1 (remainder f) ≤ wienerNorm ρ 2 f :=
    hRf.2.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hfs (wienerNorm_nonneg ρ 2 f)])
  have hLB := product_difference_of_bounds hρ (linear f) (linear g) (tangent f) (tangent g)
    hLf0.1 hLf1.1 hLg0.1 hLg1.1 hBf0.1 hBf1.1 hBg0.1 hBg1.1
    hLf0.2 hLf1.2 hBg0.2 hBg1.2 hLD0.2 hLD1.2 hBD0.2 hBD1.2
  have hRB := product_difference_of_bounds hρ (remainder f) (remainder g) (tangent f) (tangent g)
    hRf.1 hRf.2.1 hRg.1 hRg.2.1 hBf0.1 hBf1.1 hBg0.1 hBg1.1
    hRf0 hRf1 hBg0.2 hBg1.2 hRD.2.2.1 hRD.2.2.2 hBD0.2 hBD1.2
  let a := wienerNorm ρ 1 f
  let b := wienerNorm ρ 1 g
  let c := wienerNorm ρ 2 f
  let d := wienerNorm ρ 2 g
  let D := wienerNorm ρ 1 (f - g)
  let E := wienerNorm ρ 2 (f - g)
  have ha : 0 ≤ a := wienerNorm_nonneg ρ 1 f
  have hb : 0 ≤ b := wienerNorm_nonneg ρ 1 g
  have hc : 0 ≤ c := wienerNorm_nonneg ρ 2 f
  have hd : 0 ≤ d := wienerNorm_nonneg ρ 2 g
  have hD : 0 ≤ D := wienerNorm_nonneg ρ 1 (f - g)
  have hE : 0 ≤ E := wienerNorm_nonneg ρ 2 (f - g)
  have hsum : a+b ≤ 1 := by dsimp only [a,b]; linarith only [hfs,hgs]
  have hRB0 : pairWienerNorm ρ 0 (convolution (remainder f) (tangent f)-
      convolution (remainder g) (tangent g)) ≤ 2*(a+b)*D := by
    have hp := mul_le_mul_of_nonneg_right hgs (by positivity : 0 ≤ 2*(a+b)*D)
    have hbD := mul_nonneg hb hD
    nlinarith only [hRB.2.2.1,hp,hbD]
  have hRB1 : pairWienerNorm ρ 1 (convolution (remainder f) (tangent f)-
      convolution (remainder g) (tangent g)) ≤ 2*(a+b)*E+4*(c+d)*D := by
    have hp := mul_le_mul_of_nonneg_right hgs
      (by positivity : 0 ≤ 2*(a+b)*E+4*(c+d)*D)
    have hq := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ 2*D*d)
    have hbE := mul_nonneg hb hE
    have hcD := mul_nonneg hc hD
    nlinarith only [hRB.2.2.2,hp,hq,hbE,hcD]
  have he : nonlinearArray f-nonlinearArray g =
      Complex.I • (remainder f-remainder g)+
        (convolution (linear f) (tangent f)-convolution (linear g) (tangent g))+
        (convolution (remainder f) (tangent f)-convolution (remainder g) (tangent g)) := by
    unfold nonlinearArray
    module
  have hI0 := pair_smul ρ 0 Complex.I (remainder f-remainder g) hRD.1
  have hI1 := pair_smul ρ 1 Complex.I (remainder f-remainder g) hRD.2.1
  simp only [Complex.norm_I,one_mul] at hI0 hI1
  have hA0 := pair_add ρ 0 _ _ hI0.1 hLB.1
  have hA1 := pair_add ρ 1 _ _ hI1.1 hLB.2.1
  have hN0 := pair_add ρ 0 _ _ hA0.1 hRB.1
  have hN1 := pair_add ρ 1 _ _ hA1.1 hRB.2.1
  rw [he]
  refine ⟨hN0.1,hN1.1,?_,?_⟩
  · have h0 := hRD.2.2.1
    rw [← hI0.2] at h0
    nlinarith only [hN0.2,hA0.2,h0,hLB.2.2.1,hRB0]
  · have h1 := hRD.2.2.2
    rw [← hI1.2] at h1
    nlinarith only [hN1.2,hA1.2,h1,hLB.2.2.2,hRB1,mul_nonneg (add_nonneg ha hb) hE]


theorem velocity_sub_row (ε : ℝ) (f g : ℤ → ℂ) :
    velocityCoefficients ε f-velocityCoefficients ε g =
      ((-ε/Real.pi : ℝ) : ℂ) • TwoAngleVelocityRow.coefficients (nonlinearArray f-nonlinearArray g) := by
  funext m
  simp only [velocityCoefficients,TwoAngleVelocityRow.coefficients,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem velocity_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) (ε : ℝ) :
    Summable (fun m => weight ρ 0 m * ‖(velocityCoefficients ε f-velocityCoefficients ε g) m‖) ∧
      Summable (fun m => weight ρ 1 m * ‖(velocityCoefficients ε f-velocityCoefficients ε g) m‖) ∧
      wienerNorm ρ 0 (velocityCoefficients ε f-velocityCoefficients ε g) ≤
        32* |ε| *(wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 1 (f - g) ∧
      wienerNorm ρ 1 (velocityCoefficients ε f-velocityCoefficients ε g) ≤
        32* |ε| *((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f - g)+
          (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f - g)) := by
  have hN := nonlinear_difference hρ hf hg hfs hgs
  have hV0 := normalized_row_bound hρ 0 ε hN.1
  have hV1 := normalized_row_bound hρ 1 ε hN.2.1
  rw [velocity_sub_row]
  refine ⟨hV0.1,hV1.1,?_,?_⟩
  · have h0 := hV0.2.trans (mul_le_mul_of_nonneg_left hN.2.2.1 (by positivity : 0 ≤ 2* |ε|))
    have hn := mul_nonneg (abs_nonneg ε) (mul_nonneg
      (add_nonneg (wienerNorm_nonneg ρ 1 f) (wienerNorm_nonneg ρ 1 g)) (wienerNorm_nonneg ρ 1 (f - g)))
    nlinarith only [h0,hn]
  · have h1 := hV1.2.trans (mul_le_mul_of_nonneg_left hN.2.2.2 (by positivity : 0 ≤ 2* |ε|))
    have hn := mul_nonneg (abs_nonneg ε) (add_nonneg
      (mul_nonneg (add_nonneg (wienerNorm_nonneg ρ 1 f) (wienerNorm_nonneg ρ 1 g)) (wienerNorm_nonneg ρ 2 (f - g)))
      (mul_nonneg (add_nonneg (wienerNorm_nonneg ρ 2 f) (wienerNorm_nonneg ρ 2 g)) (wienerNorm_nonneg ρ 1 (f - g))))
    nlinarith only [h1,hn]

end EulerLean.Patch.RegularLogRemainderDifference
