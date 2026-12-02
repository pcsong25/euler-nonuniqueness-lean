import EulerLean.Foundation.ACBarrierComparison

/-!
# Actual scalar comparison for the source support rate

Source: (7.9) and its comparison argument, PDF pages 79--80. On the
positive excursion of R minus a positive barrier, both inverse powers
are decreasing. The cubic cost is locally Lipschitz on the stopped
radius interval [0,1], with the genuine integrable coefficient 3 C k.
The proved AC positive-part comparison then rules out the excursion.
This is a scalar calculus lemma: the actual transported support's AC,
conditional derivative estimate and the constructed barrier's genuine
supersolution property must be proved before its physical application.
-/

noncomputable section
namespace EulerLean.Patch.SupportRadiusComparison

open Set Filter MeasureTheory
open scoped Topology

def rate (C η elapsed H k R : ℝ) : ℝ :=
  C * (η / R ^ 2 + η ^ 3 * (1 + elapsed) ^ 4 / R ^ 12 +
    η ^ 2 * (1 + H) + k * R ^ 3)

/-- The singular terms have the favorable sign; only the actual cubic
coefficient contributes to the excursion's linear growth. -/
theorem rate_sub_le {C η elapsed H k R B : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hk : 0 ≤ k)
    (hB : 0 < B) (hBR : B ≤ R) (hR : R ≤ 1) :
    rate C η elapsed H k R - rate C η elapsed H k B ≤ 3 * C * k * (R - B) := by
  have hRp : 0 < R := hB.trans_le hBR
  have h1 : η / R ^ 2 ≤ η / B ^ 2 :=
    div_le_div_of_nonneg_left hη (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le hBR 2)
  have h2 : η ^ 3 * (1 + elapsed) ^ 4 / R ^ 12 ≤ η ^ 3 * (1 + elapsed) ^ 4 / B ^ 12 :=
    div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hη 3) (by positivity))
      (pow_pos hB _) (pow_le_pow_left₀ hB.le hBR 12)
  have hB1 : B ≤ 1 := hBR.trans hR
  have hR2 : R ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hRp.le (sub_nonneg.mpr hR)]
  have hB2 : B ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hB.le (sub_nonneg.mpr hB1)]
  have hRB : R * B ≤ 1 :=
    (mul_le_mul hR hB1 hB.le zero_le_one).trans_eq (by ring)
  have hcube : R ^ 3 - B ^ 3 ≤ 3 * (R - B) := by
    have hx := mul_le_mul_of_nonneg_right (show R ^ 2 + R * B + B ^ 2 ≤ 3 by linarith)
      (sub_nonneg.mpr hBR)
    nlinarith only [hx]
  have hkcube := mul_le_mul_of_nonneg_left hcube hk
  unfold rate
  have hinner : η / R ^ 2 + η ^ 3 * (1 + elapsed) ^ 4 / R ^ 12 + η ^ 2 * (1 + H) + k * R ^ 3 -
      (η / B ^ 2 + η ^ 3 * (1 + elapsed) ^ 4 / B ^ 12 + η ^ 2 * (1 + H) + k * B ^ 3) ≤
      3 * k * (R - B) := by nlinarith only [h1, h2, hkcube]
  nlinarith only [mul_le_mul_of_nonneg_left hinner hC]

/-- Integrable coefficients suffice. The actual support rate is needed
only on a positive excursion, where the contact radius is off center.
There is no differentiable-maximizer or last-crossing assumption. -/
theorem le_barrier {R B k H : ℝ → ℝ} {T C η spre : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hR : AbsolutelyContinuousOnInterval R 0 T)
    (hB : AbsolutelyContinuousOnInterval B 0 T)
    (hinit : R 0 ≤ B 0)
    (hBpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < B t)
    (hstop : ∀ t ∈ Icc (0 : ℝ) T, R t ≤ 1)
    (hki : Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hk : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), 0 ≤ k t)
    (hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      B t < R t → deriv R t ≤ rate C η (spre + t) (H t) (k t) (R t))
    (hBarrier : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      rate C η (spre + t) (H t) (k t) (B t) ≤ deriv B t) :
    ∀ t ∈ Icc (0 : ℝ) T, R t ≤ B t := by
  have hdiff : AbsolutelyContinuousOnInterval (fun t => R t - B t) 0 T := hR.sub hB
  have hcomp := ACBarrierComparison.nonpos hT hdiff (sub_nonpos.mpr hinit)
    (hki.const_mul (3 * C))
  have hbd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      0 < R t - B t → deriv (fun s => R s - B s) t ≤ (3 * C * k t) * (R t - B t) := by
    filter_upwards [hR.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      hB.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      hk, hRate, hBarrier, ae_restrict_mem measurableSet_Ioo] with t hRt hBt hkt hrate hbar ht
    intro hpos
    have htm : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have hu : t ∈ uIcc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using htm
    change deriv (R - B) t ≤ _
    rw [deriv_sub (hRt hu) (hBt hu)]
    have hBR : B t < R t := sub_pos.mp hpos
    have hs := rate_sub_le (elapsed := spre + t) (H := H t) hC hη hkt (hBpos t htm) hBR.le (hstop t htm)
    linarith only [hrate hBR, hbar, hs]
  exact fun t ht => sub_nonpos.mp (hcomp hbd t ht)

end EulerLean.Patch.SupportRadiusComparison
