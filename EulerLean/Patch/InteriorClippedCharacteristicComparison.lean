import EulerLean.Patch.ClippedScalarRadius
import EulerLean.Patch.SupportRadiusComparison
import EulerLean.Foundation.InteriorACBarrierComparison

/-!
# Closed characteristic comparison from compact-interior power AC

Source: the scalar support comparison after (7.9), PDF pp.79--80.
The ORIGINAL nonnegative radius and its actual even power are retained.
Closed power continuity and genuine AC on every compact INTERIOR
interval derive the clipped root's closed continuity and local AC.
Neither global power/clip AC nor maximum AC is an input or conclusion.

A strict actual initial radius/barrier inequality and strict clip margin
make the initial clipped-minus-barrier value negative. On a positive
excursion the clip is the original radius, the SAME common-time jet
and rate apply, and favorable inverse powers leave the genuine L1
coefficient 3 C k. The proved interior-local AC comparison then gives
ALL original closed times and ALL labels, including both endpoints.
No future comparison, label hitting time, differentiable maximum,
endpoint jet, phase change or physical-clock reset is supplied.
This is a generic comparison consumer; actual label regularity, source
rate, stopped radius cap and barrier supersolution are separate proofs.
-/

noncomputable section
namespace EulerLean.Patch.InteriorClippedCharacteristicComparison
open Set Filter MeasureTheory ClippedScalarRadius
open scoped Topology

theorem continuous_clippedRoot (δ : ℝ) : Continuous (clippedRoot δ) := by
  exact (continuous_const.max continuous_id).rpow_const (fun _ => Or.inr (by norm_num))

theorem absolutelyContinuous_clippedRoot_interval {m : ℝ → ℝ} {a b δ : ℝ}
    (hδ : 0 < δ) (hm : AbsolutelyContinuousOnInterval m a b) :
    AbsolutelyContinuousOnInterval (fun t => clippedRoot δ (m t)) a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hm.continuousOn
  obtain ⟨L, hL⟩ := exists_lipschitzOn_clippedRoot hδ (-M) M
  apply IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn hm hL
  intro t ht
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hM t ht)

theorem labels_le {A : Type*} {K : Set A} {r q : ℝ → A → ℝ}
    {B k H : ℝ → ℝ} {T C η spre δ : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hr : ∀ t x, 0 ≤ r t x)
    (hPowerC0 : ∀ x ∈ K, ContinuousOn (fun t => r t x ^ 24) (Icc 0 T))
    (hPowerLocal : ∀ x ∈ K, ∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, a ≤ b →
      AbsolutelyContinuousOnInterval (fun t => r t x ^ 24) a b)
    (hB : AbsolutelyContinuousOnInterval B 0 T)
    (hδB : ∀ t ∈ Icc (0 : ℝ) T, δ ≤ B t)
    (hδB0 : δ < B 0) (hinit : ∀ x ∈ K, r 0 x < B 0)
    (hstop : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, r t x ≤ 1)
    (hki : Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hk : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), 0 ≤ k t)
    (hjet : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ K,
      B t < clippedRoot δ (r t x ^ 24) →
        HasDerivAt (fun s => clippedRoot δ (r s x ^ 24)) (q t x) t)
    (hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ K,
      B t < r t x → q t x ≤ SupportRadiusComparison.rate C η (spre + t) (H t) (k t) (r t x))
    (hBarrier : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      SupportRadiusComparison.rate C η (spre + t) (H t) (k t) (B t) ≤ deriv B t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, r t x ≤ B t := by
  have hBC : ContinuousOn B (Icc (0 : ℝ) T) :=
    hB.continuousOn.mono Icc_subset_uIcc
  intro t ht x hx
  let f := fun s => clippedRoot δ (r s x ^ 24)
  have hfC : ContinuousOn f (Icc (0 : ℝ) T) :=
    (continuous_clippedRoot δ).comp_continuousOn (hPowerC0 x hx)
  have hfLocal (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) T)
      (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) T) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (fun s => f s - B s) a b := by
    apply (absolutelyContinuous_clippedRoot_interval hδ (hPowerLocal x hx a ha b hb hab)).sub
    apply hB.mono
    rw [uIcc_of_le hab, uIcc_of_le hT]
    exact Icc_subset_Icc ha.1.le hb.2.le
  have hf0 : f 0 < B 0 := by
    rw [show f 0 = max δ (r 0 x) from clippedRoot_pow hδ (hr 0 x)]
    exact max_lt hδB0 (hinit x hx)
  have hbound : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      0 < f s - B s → deriv (fun z => f z - B z) s ≤ (3 * C * k s) * (f s - B s) := by
    filter_upwards [hjet, hRate, hBarrier, hk,
      hB.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with s hjs hrs hbar hks hBs hsm
    intro hexc
    have hsmc : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hsm
    have hsmu : s ∈ uIcc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using hsmc
    have hbf : B s < f s := sub_pos.mp hexc
    have hbr : B s < r s x := radius_lt_of_barrier_lt hδ (hr s x) (hδB s hsmc) hbf
    have heq : f s = r s x := by
      rw [show f s = max δ (r s x) from clippedRoot_pow hδ (hr s x)]
      exact max_eq_right ((hδB s hsmc).trans hbr.le)
    have hd : deriv (fun z => f z - B z) s = q s x - deriv B s :=
      ((hjs x hx hbf).sub (hBs hsmu).hasDerivAt).deriv
    rw [hd, heq]
    have hdiff := SupportRadiusComparison.rate_sub_le (elapsed := spre + s) (H := H s)
      hC hη hks (hδ.trans_le (hδB s hsmc)) hbr.le (hstop s hsmc x hx)
    linarith only [hrs x hx hbr, hbar, hdiff]
  have hcomp := InteriorACBarrierComparison.nonpos hT (hfC.sub hBC) hfLocal
    (sub_neg.mpr hf0) (hki.const_mul (3 * C)) hbound
  have hrf : r t x ≤ f t := by
    rw [show f t = max δ (r t x) from clippedRoot_pow hδ (hr t x)]
    exact le_max_right _ _
  exact hrf.trans (sub_nonpos.mp (hcomp t ht))

end EulerLean.Patch.InteriorClippedCharacteristicComparison
