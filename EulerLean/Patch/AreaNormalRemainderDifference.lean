/-
# Actual full area-remainder tame difference

Source PDF p.84: the SAME area coefficients are the actual full normal
remainder plus its product with the graph and the bounded sign commutator.
All differences/products are genuinely weighted summable BEFORE comparison.
The bounded commutator difference uses only W1; the full difference obeys
2048*|epsilon|*(2*exp(rho)+1)^2*(S1*D2+S2*D1).
Only each graph's W1 norm is at most one half; W2 need not be small.
This is a fixed-graph coefficient estimate, before area inversion/chart
composition or any contour time evolution. No desired remainder estimate
or product-summability certificate is supplied as an assumption.
-/
import EulerLean.Patch.AreaNormalRemainder
import EulerLean.Patch.RadialNormalRemainderDifference

noncomputable section
namespace EulerLean.Patch.AreaNormalRemainderDifference
open CircularMultiplier WienerConvolution WienerLogDifference WienerNormalRemainder
open RadialNormalRemainder AreaLinearCommutator

theorem boundedPart_sub (ε : ℝ) (f g : ℤ → ℂ) :
    boundedPart ε f-boundedPart ε g = boundedPart ε (f-g) := by
  funext m
  simp only [boundedPart,Pi.sub_apply]
  ring

theorem commutator_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 1 m * ‖g m‖)) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖(commutator ε f-commutator ε g) m‖) ∧
      wienerNorm ρ 1 (commutator ε f-commutator ε g) ≤ 3* |ε| *
        ((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 0 (f-g)+
          (wienerNorm ρ 0 f+wienerNorm ρ 0 g)*wienerNorm ρ 1 (f-g)) := by
  have hf0 := (summable_lower (k:=0) hf).1
  have hg0 := (summable_lower (k:=0) hg).1
  have hd1 := weighted_sub _ (fun m => (weight_pos ρ 1 m).le) f g hf hg
  have hd0 := (summable_lower (k:=0) hd1).1
  have hBf0 := boundedPart_weighted ρ 0 ε hf0
  have hBf1 := boundedPart_weighted ρ 1 ε hf
  have hBg0 := boundedPart_weighted ρ 0 ε hg0
  have hBg1 := boundedPart_weighted ρ 1 ε hg
  have hBD0 := boundedPart_weighted ρ 0 ε hd0
  have hBD1 := boundedPart_weighted ρ 1 ε hd1
  rw [← boundedPart_sub ε f g] at hBD0 hBD1
  have hl := one_angle_weight_laws hρ
  have hP := product_difference_bounds (weight ρ 0) (weight ρ 1) hl.1 (order_step ρ 0) hl.2.2.1 hl.2.2.2
    f g (boundedPart ε f) (boundedPart ε g) hf0 hf hg0 hg hBf0.1 hBf1.1 hBg0.1 hBg1.1
  have hFF := product_difference_bounds (weight ρ 0) (weight ρ 1) hl.1 (order_step ρ 0) hl.2.2.1 hl.2.2.2
    f g f g hf0 hf hg0 hg hf0 hf hg0 hg
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hPb : wienerNorm ρ 1 (convolution f (boundedPart ε f)-convolution g (boundedPart ε g)) ≤
      |ε| *((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 0 (f-g)+
        (wienerNorm ρ 0 f+wienerNorm ρ 0 g)*wienerNorm ρ 1 (f-g)) := by
    have hb : wienerNorm ρ 1 (convolution f (boundedPart ε f)-convolution g (boundedPart ε g)) ≤
        (wienerNorm ρ 1 f*wienerNorm ρ 0 (boundedPart ε f-boundedPart ε g)+
          wienerNorm ρ 0 f*wienerNorm ρ 1 (boundedPart ε f-boundedPart ε g))+
        (wienerNorm ρ 1 (f-g)*wienerNorm ρ 0 (boundedPart ε g)+
          wienerNorm ρ 0 (f-g)*wienerNorm ρ 1 (boundedPart ε g)) := hP.2.2.2
    exact (hb.trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hBD0.2 (hN ρ 1 f))
        (mul_le_mul_of_nonneg_left hBD1.2 (hN ρ 0 f)))
      (add_le_add (mul_le_mul_of_nonneg_left hBg0.2 (hN ρ 1 (f-g)))
        (mul_le_mul_of_nonneg_left hBg1.2 (hN ρ 0 (f-g)))))).trans_eq (by ring)
  have hFFb : wienerNorm ρ 1 (convolution f f-convolution g g) ≤
      (wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 0 (f-g)+
        (wienerNorm ρ 0 f+wienerNorm ρ 0 g)*wienerNorm ρ 1 (f-g) := by
    have hb : wienerNorm ρ 1 (convolution f f-convolution g g) ≤
        (wienerNorm ρ 1 f*wienerNorm ρ 0 (f-g)+wienerNorm ρ 0 f*wienerNorm ρ 1 (f-g))+
          (wienerNorm ρ 1 (f-g)*wienerNorm ρ 0 g+wienerNorm ρ 0 (f-g)*wienerNorm ρ 1 g) := hFF.2.2.2
    exact hb.trans_eq (by ring)
  have hBF := boundedPart_weighted ρ 1 ε hFF.2.1
  have hC := weighted_smul ρ 1 (1/2:ℂ) hBF.1
  have hCb : wienerNorm ρ 1 ((1/2:ℂ) • boundedPart ε (convolution f f-convolution g g)) ≤
      (1/2:ℝ)* |ε| *((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 0 (f-g)+
        (wienerNorm ρ 0 f+wienerNorm ρ 0 g)*wienerNorm ρ 1 (f-g)) := by
    rw [hC.2]
    norm_num only [norm_div,norm_one,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left
      (hBF.2.trans (mul_le_mul_of_nonneg_left hFFb (abs_nonneg ε))) (by norm_num)).trans_eq (by ring)
  have he : commutator ε f-commutator ε g =
      (convolution f (boundedPart ε f)-convolution g (boundedPart ε g))-
        (1/2:ℂ) • boundedPart ε (convolution f f-convolution g g) := by
    rw [commutator_eq_bounded hρ hf ε,commutator_eq_bounded hρ hg ε]
    unfold boundedCommutator
    rw [← boundedPart_sub]
    module
  have hsub := weighted_sub_bound ρ 1 hP.2.1 hC.1
  rw [he]
  refine ⟨hsub.1,?_⟩
  have hb := hsub.2.trans (add_le_add hPb hCb)
  have hn := mul_nonneg (abs_nonneg ε) (add_nonneg
    (mul_nonneg (add_nonneg (hN ρ 1 f) (hN ρ 1 g)) (hN ρ 0 (f-g)))
    (mul_nonneg (add_nonneg (hN ρ 0 f) (hN ρ 0 g)) (hN ρ 1 (f-g))))
  nlinarith only [hb,hn]


theorem normal_product_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1/2) (hgs : wienerNorm ρ 1 g ≤ 1/2) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖(convolution f (RadialNormalRemainder.coefficients ε f)-
      convolution g (RadialNormalRemainder.coefficients ε g)) m‖) ∧
      wienerNorm ρ 1 (convolution f (RadialNormalRemainder.coefficients ε f)-
        convolution g (RadialNormalRemainder.coefficients ε g)) ≤
          wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g)+
            64* |ε| *phase ρ^2*(wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f-g) := by
  have hf1 := summable_lower (k:=1) hf
  have hg1 := summable_lower (k:=1) hg
  have hf0 := summable_lower (k:=0) hf1.1
  have hg0 := summable_lower (k:=0) hg1.1
  have hd2 := weighted_sub _ (fun m => (weight_pos ρ 2 m).le) f g hf hg
  have hd1 := summable_lower (k:=1) hd2
  have hd0 := summable_lower (k:=0) hd1.1
  have hNf := RadialNormalRemainder.weighted_bound hρ hf hfs ε
  have hNg := RadialNormalRemainder.weighted_bound hρ hg hgs ε
  have hNf0 := summable_lower (k:=0) hNf.1
  have hNg0 := summable_lower (k:=0) hNg.1
  have hND := RadialNormalRemainderDifference.weighted_difference hρ hf hg hfs hgs ε
  have hND0 := summable_lower (k:=0) hND.1
  have hl := one_angle_weight_laws hρ
  have hP := product_difference_bounds (weight ρ 0) (weight ρ 1) hl.1 (order_step ρ 0) hl.2.2.1 hl.2.2.2
    f g (RadialNormalRemainder.coefficients ε f) (RadialNormalRemainder.coefficients ε g)
    hf0.1 hf1.1 hg0.1 hg1.1 hNf0.1 hNf.1 hNg0.1 hNg.1
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hb : wienerNorm ρ 1 (convolution f (RadialNormalRemainder.coefficients ε f)-
      convolution g (RadialNormalRemainder.coefficients ε g)) ≤
      2*wienerNorm ρ 1 f*wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g)+
        2*wienerNorm ρ 1 (f-g)*wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε g) := by
    have hb' : wienerNorm ρ 1 (convolution f (RadialNormalRemainder.coefficients ε f)-
        convolution g (RadialNormalRemainder.coefficients ε g)) ≤
        (wienerNorm ρ 1 f*wienerNorm ρ 0 (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g)+
          wienerNorm ρ 0 f*wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g))+
        (wienerNorm ρ 1 (f-g)*wienerNorm ρ 0 (RadialNormalRemainder.coefficients ε g)+
          wienerNorm ρ 0 (f-g)*wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε g)) := hP.2.2.2
    exact (hb'.trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hND0.2 (hN ρ 1 f))
        (mul_le_mul_of_nonneg_right hf0.2 (hN ρ 1 _)))
      (add_le_add (mul_le_mul_of_nonneg_left hNg0.2 (hN ρ 1 (f-g)))
        (mul_le_mul_of_nonneg_right hd0.2 (hN ρ 1 _))))).trans_eq (by ring)
  have hsmall := mul_le_mul_of_nonneg_right hfs
    (hN ρ 1 (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g))
  have hNg' : wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε g) ≤
      32* |ε| *phase ρ^2*wienerNorm ρ 2 g := by
    have hs := mul_le_mul_of_nonneg_right hgs
      (mul_nonneg (mul_nonneg (abs_nonneg ε) (sq_nonneg (phase ρ))) (hN ρ 2 g))
    nlinarith only [hNg.2,hs]
  have hmult : 0 ≤ 2*wienerNorm ρ 1 (f-g) := mul_nonneg (by norm_num) (hN ρ 1 (f-g))
  have hNg'' := mul_le_mul_of_nonneg_left hNg' hmult
  have hmore := mul_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg ε) (sq_nonneg (phase ρ))) (hN ρ 2 f)) (hN ρ 1 (f-g))
  refine ⟨hP.2.1,?_⟩
  nlinarith only [hb,hsmall,hNg'',hmore]

theorem weighted_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1/2) (hgs : wienerNorm ρ 1 g ≤ 1/2) (ε : ℝ) :
    Summable (fun m => weight ρ 1 m * ‖(AreaNormalRemainder.coefficients ε f-
      AreaNormalRemainder.coefficients ε g) m‖) ∧
      wienerNorm ρ 1 (AreaNormalRemainder.coefficients ε f-AreaNormalRemainder.coefficients ε g) ≤
        2048* |ε| *phase ρ^2*
          ((wienerNorm ρ 1 f+wienerNorm ρ 1 g)*wienerNorm ρ 2 (f-g)+
            (wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f-g)) := by
  have hf1 := summable_lower (k:=1) hf
  have hg1 := summable_lower (k:=1) hg
  have hf0 := summable_lower (k:=0) hf1.1
  have hg0 := summable_lower (k:=0) hg1.1
  have hd2 := weighted_sub _ (fun m => (weight_pos ρ 2 m).le) f g hf hg
  have hd1 := summable_lower (k:=1) hd2
  have hd0 := summable_lower (k:=0) hd1.1
  have hN := RadialNormalRemainderDifference.weighted_difference hρ hf hg hfs hgs ε
  have hP := normal_product_difference hρ hf hg hfs hgs ε
  have hC := commutator_difference hρ hf1.1 hg1.1 ε
  have hA := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hN.1 hP.1
  have hB := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hA.1 hC.1
  have he : AreaNormalRemainder.coefficients ε f-AreaNormalRemainder.coefficients ε g =
      (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g)+
        (convolution f (RadialNormalRemainder.coefficients ε f)-convolution g (RadialNormalRemainder.coefficients ε g))+
        (commutator ε f-commutator ε g) := by
    unfold AreaNormalRemainder.coefficients
    abel
  have hNorm := RegularLogRemainderDifference.wienerNorm_nonneg
  have hS1 := add_nonneg (hNorm ρ 1 f) (hNorm ρ 1 g)
  have hS2 := add_nonneg (hNorm ρ 2 f) (hNorm ρ 2 g)
  have hS : wienerNorm ρ 1 f+wienerNorm ρ 1 g ≤ wienerNorm ρ 2 f+wienerNorm ρ 2 g :=
    add_le_add hf1.2 hg1.2
  have hS0 : wienerNorm ρ 0 f+wienerNorm ρ 0 g ≤ wienerNorm ρ 2 f+wienerNorm ρ 2 g :=
    add_le_add (hf0.2.trans hf1.2) (hg0.2.trans hg1.2)
  have hC' : wienerNorm ρ 1 (commutator ε f-commutator ε g) ≤
      6* |ε| *phase ρ^2*(wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f-g) := by
    have hb := hC.2.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hS hd0.2 (hNorm ρ 0 (f-g)) hS2)
      (mul_le_mul_of_nonneg_right hS0 (hNorm ρ 1 (f-g)))) (by positivity : 0 ≤ 3* |ε|))
    have hphase : 1 ≤ phase ρ^2 := by nlinarith only [phase_one_le ρ]
    have hp := mul_le_mul_of_nonneg_right hphase
      (mul_nonneg (abs_nonneg ε) (mul_nonneg hS2 (hNorm ρ 1 (f-g))))
    nlinarith only [hb,hp]
  rw [he]
  refine ⟨hB.1,?_⟩
  have hb : wienerNorm ρ 1
      ((RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g)+
        (convolution f (RadialNormalRemainder.coefficients ε f)-convolution g (RadialNormalRemainder.coefficients ε g))+
        (commutator ε f-commutator ε g)) ≤
      wienerNorm ρ 1 (RadialNormalRemainder.coefficients ε f-RadialNormalRemainder.coefficients ε g)+
        wienerNorm ρ 1 (convolution f (RadialNormalRemainder.coefficients ε f)-convolution g (RadialNormalRemainder.coefficients ε g))+
        wienerNorm ρ 1 (commutator ε f-commutator ε g) :=
    hB.2.trans (add_le_add hA.2 le_rfl)
  have hb' := hb.trans (add_le_add (add_le_add hN.2 (hP.2.trans (add_le_add hN.2 le_rfl))) hC')
  have hFirst := mul_nonneg (mul_nonneg (abs_nonneg ε) (sq_nonneg (phase ρ)))
    (mul_nonneg hS1 (hNorm ρ 2 (f-g)))
  have hSecond := mul_nonneg (mul_nonneg (abs_nonneg ε) (sq_nonneg (phase ρ)))
    (mul_nonneg hS2 (hNorm ρ 1 (f-g)))
  nlinarith only [hb',hFirst,hSecond]

end EulerLean.Patch.AreaNormalRemainderDifference
