import EulerLean.Patch.WienerReciprocalLaw

/-!
# Genuine tame differences of the reciprocal coefficient remainder

The formal resolvent law is proved from genuine Banach sums in the
dependency. Subtraction, the actual convolution product-difference law
and absorption give the bounds 4*D0 and 4*D1+8*(F1+G1)*D0. Weighted
summability of both remainders, their difference and the product difference
is proved before the norm inequalities. Only the zero-order input norms
are small; no first-order smallness or pointwise reciprocal oracle occurs.
-/

noncomputable section
namespace EulerLean.Patch.WienerReciprocalDifference
open WienerLogSeries WienerLogDifference WienerReciprocalSeries WienerReciprocalLaw WienerConvolution

variable {G : Type*}

theorem negative_triangle (w : G → ℝ) (hw : ∀ a, 0 ≤ w a) (f g : G → ℂ)
    (hf : Summable (fun a => w a * ‖f a‖)) (hg : Summable (fun a => w a * ‖g a‖)) :
    coefficientNorm w (-f - g) ≤ coefficientNorm w f + coefficientNorm w g := by
  have he : -f - g = -(f + g) := by abel
  rw [he]
  simpa only [coefficientNorm, Pi.neg_apply, norm_neg] using (weighted_add w hw f g hf hg).2

variable [AddMonoid G]

theorem tame_difference (w v : G → ℝ)
    (hw : ∀ a, 1 ≤ w a) (hdom : ∀ a, w a ≤ v a)
    (hwprod : ∀ a b, w (a + b) ≤ w a * w b)
    (hvprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b)
    (f g : G → ℂ) (hf : Summable (fun a => v a * ‖f a‖))
    (hg : Summable (fun a => v a * ‖g a‖))
    (hsmallf : coefficientNorm w f ≤ 1 / 2) (hsmallg : coefficientNorm w g ≤ 1 / 2) :
    Summable (fun a => w a * ‖(remainder f - remainder g) a‖) ∧
      Summable (fun a => v a * ‖(remainder f - remainder g) a‖) ∧
      coefficientNorm w (remainder f - remainder g) ≤ 4 * coefficientNorm w (f - g) ∧
      coefficientNorm v (remainder f - remainder g) ≤ 4 * coefficientNorm v (f - g) +
        8 * (coefficientNorm v f + coefficientNorm v g) * coefficientNorm w (f - g) := by
  have hw0 (a : G) : 0 ≤ w a := zero_le_one.trans (hw a)
  have hv0 (a : G) : 0 ≤ v a := (hw0 a).trans (hdom a)
  have hf0 : Summable (fun a => w a * ‖f a‖) := hf.of_nonneg_of_le
    (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
    (fun a => mul_le_mul_of_nonneg_right (hdom a) (norm_nonneg _))
  have hg0 : Summable (fun a => w a * ‖g a‖) := hg.of_nonneg_of_le
    (fun a => mul_nonneg (hw0 a) (norm_nonneg _))
    (fun a => mul_le_mul_of_nonneg_right (hdom a) (norm_nonneg _))
  have hRf := summable_and_bounds w v hw hdom hwprod hvprod f hf hsmallf
  have hRg := summable_and_bounds w v hw hdom hwprod hvprod g hg hsmallg
  have hd0 := weighted_sub w hw0 f g hf0 hg0
  have hd1 := weighted_sub v hv0 f g hf hg
  have hD0 := weighted_sub w hw0 (remainder f) (remainder g) hRf.1 hRg.1
  have hD1 := weighted_sub v hv0 (remainder f) (remainder g) hRf.2.1 hRg.2.1
  have hP := product_difference_bounds w v hw hdom hwprod hvprod f g (remainder f) (remainder g)
    hf0 hf hg0 hg hRf.1 hRf.2.1 hRg.1 hRg.2.1
  have hEq : remainder f - remainder g = -(f - g) -
      (convolution f (remainder f) - convolution g (remainder g)) := by
    have hh := congrArg₂ (fun x y : G → ℂ => x - y)
      (resolvent w hw hwprod f hf0 hsmallf).2 (resolvent w hw hwprod g hg0 hsmallg).2
    exact hh.trans (by abel)
  have hTri0 := negative_triangle w hw0 (f - g)
    (convolution f (remainder f) - convolution g (remainder g)) hd0 hP.1
  have hTri1 := negative_triangle v hv0 (f - g)
    (convolution f (remainder f) - convolution g (remainder g)) hd1 hP.2.1
  rw [← hEq] at hTri0 hTri1
  have hwNN (a : G → ℂ) : 0 ≤ coefficientNorm w a :=
    tsum_nonneg (fun x => mul_nonneg (hw0 x) (norm_nonneg _))
  have hvNN (a : G → ℂ) : 0 ≤ coefficientNorm v a :=
    tsum_nonneg (fun x => mul_nonneg (hv0 x) (norm_nonneg _))
  have hRg0 : coefficientNorm w (remainder g) ≤ 1 := by
    linarith only [hRg.2.2.1, hsmallg]
  have hbound0 : coefficientNorm w (remainder f - remainder g) ≤ 4 * coefficientNorm w (f - g) := by
    have h1 := mul_le_mul_of_nonneg_right hsmallf (hwNN (remainder f - remainder g))
    have h2 := mul_le_mul_of_nonneg_left hRg0 (hwNN (f - g))
    nlinarith only [hTri0, hP.2.2.1, h1, h2]
  refine ⟨hD0, hD1, hbound0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hbound0 (hvNN f)
  have h2 := mul_le_mul_of_nonneg_right hsmallf (hvNN (remainder f - remainder g))
  have h3 := mul_le_mul_of_nonneg_left hRg0 (hvNN (f - g))
  have h4 := mul_le_mul_of_nonneg_left hRg.2.2.2.1 (hwNN (f - g))
  nlinarith only [hTri1, hP.2.2.2, h1, h2, h3, h4]

end EulerLean.Patch.WienerReciprocalDifference
