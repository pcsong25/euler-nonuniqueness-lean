import EulerLean.Foundation.ACBarrierComparison

/-!
# Genuine stable scalar comparison from AC and damping

For an actual closed-interval AC scalar f with f(0)=0, an AE residual
|f'+a*f|<=E and actual damping a>=c>0 imply |f|<=E/c at ALL closed times.
The unchanged genuine ACBarrierComparison is applied to the two actual
curves f-E/c and -f-E/c; their true AE derivatives come from AC before comparison.
No differentiability of abs at zeros, coefficient integrability, supplied
integral law or desired stable bound is assumed. This generic calculus
leaf does not supply an Euler/source ODE or any physical data.
-/

set_option autoImplicit false

noncomputable section
namespace EulerLean.StableACBarrierBound
open Set Filter MeasureTheory

private theorem upper_bound {f a : ℝ → ℝ} {T c E : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hc : 0 < c) (hE : 0 ≤ E)
    (hzero : f 0=0)
    (hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), deriv f t+a t*f t ≤ E)
    (hLower : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), c ≤ a t) :
    ∀ t ∈ Icc (0 : ℝ) T, f t ≤ E/c := by
  let g := fun t => f t-E/c
  have hg : AbsolutelyContinuousOnInterval g 0 T := by
    simpa only [g,Pi.sub_apply] using! hf.sub
      ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => E/c)).contDiffOn.absolutelyContinuousOnInterval)
  have hinit : g 0 ≤ 0 := by dsimp only [g];rw [hzero];linarith [div_nonneg hE hc.le]
  have hD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (deriv f t) t := by
    filter_upwards [hf.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hB : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), 0 < g t → deriv g t ≤ (0 : ℝ)*g t := by
    filter_upwards [hD,hRate,hLower] with t hdt hrt hlt
    intro hpos
    have hft : E/c < f t := by dsimp only [g] at hpos;linarith
    have hf0 : 0 ≤ f t := (div_nonneg hE hc.le).trans hft.le
    have hmul := mul_le_mul_of_nonneg_right hlt hf0
    have hcap : c*(E/c)=E := by field_simp
    have hltcap := mul_lt_mul_of_pos_left hft hc
    have hder : deriv g t=deriv f t := (hdt.sub_const (E/c)).deriv
    rw [hder,zero_mul]
    nlinarith only [hrt,hmul,hcap,hltcap]
  have hResult := ACBarrierComparison.nonpos hT hg hinit
    (integrable_zero ℝ ℝ ((volume : Measure ℝ).restrict (Icc 0 T))) hB
  intro t ht
  have hh := hResult t ht
  dsimp only [g] at hh
  linarith

theorem abs_le {f a : ℝ → ℝ} {T c E : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hc : 0 < c) (hE : 0 ≤ E)
    (hzero : f 0=0)
    (hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), |deriv f t+a t*f t| ≤ E)
    (hLower : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), c ≤ a t) :
    ∀ t ∈ Icc (0 : ℝ) T, |f t| ≤ E/c := by
  have hUpper := upper_bound hT hf hc hE hzero
    (hRate.mono fun t ht => (le_abs_self _).trans ht) hLower
  have hD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (deriv f t) t := by
    filter_upwards [hf.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hNeg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      deriv (fun s => -f s) t+a t*(-f t) ≤ E := by
    filter_upwards [hD,hRate] with t hdt hrt
    have hh : deriv (fun s => -f s) t= -deriv f t := by
      simpa only [Pi.neg_apply] using! hdt.neg.deriv
    rw [hh]
    calc
      _ = -(deriv f t+a t*f t) := by ring
      _ ≤ |deriv f t+a t*f t| := neg_le_abs _
      _ ≤ E := hrt
  have hLowerResult := upper_bound hT hf.neg hc hE (by simp only [Pi.neg_apply,hzero,neg_zero]) hNeg hLower
  intro t ht
  apply _root_.abs_le.mpr
  have hh := hLowerResult t ht
  simp only [Pi.neg_apply] at hh
  exact ⟨by linarith,hUpper t ht⟩

end EulerLean.StableACBarrierBound
