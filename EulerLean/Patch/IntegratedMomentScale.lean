import EulerLean.Foundation.SublinearMomentGronwall

/-!
# Source moment scale from an actual integrable-cost differential inequality

Source: (7.7)--(7.8), PDF page 79. This is the scalar analytic implication
to be applied AFTER the actual adapted moment rate is proved. Its initial
moment bound and differential inequality are explicit hypotheses, not
claims that the transported PDE has already supplied them. The constant
depends only on coefficient integrals and never exponentially on T.
-/

noncomputable section
namespace EulerLean.Patch.IntegratedMomentScale

open Set Filter MeasureTheory
open scoped Topology

def scaleConstant (C Cinit H0 K : ℝ) : ℝ :=
  (Cinit + C * (1 + H0) / 8) ^ 8 * Real.exp (C * K)

theorem bound {m q H k : ℝ → ℝ} {T η spre C Cinit H0 K : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1) (hpre : 0 ≤ spre)
    (hC : 0 ≤ C) (hCinit : 0 ≤ Cinit) (hH0 : 0 ≤ H0)
    (hm : AbsolutelyContinuousOnInterval m 0 T) (hm0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ m t)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt m (q t) t)
    (hH : Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hk : Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hHpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t)
    (hkpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t)
    (hHi : (∫ t in 0..T, H t) ≤ H0) (hki : (∫ t in 0..T, k t) ≤ K)
    (hinit : m 0 ^ (1 / 8 : ℝ) ≤ Cinit * η * (1 + spre))
    (hrate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      q t ≤ C * η * (1 + η * H t) * m t ^ (7 / 8 : ℝ) + C * k t * m t) :
    ∀ t ∈ Icc (0 : ℝ) T,
      m t ≤ scaleConstant C Cinit H0 K * (η * (1 + spre + t)) ^ 8 := by
  let f := fun t => C * η * (1 + η * H t)
  let g := fun t => C * k t
  have hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    ((integrable_const (1 : ℝ)).add (hH.const_mul η)).const_mul (C * η)
  have hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)) := hk.const_mul C
  have hfpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ f t := by
    filter_upwards [hHpos] with t ht
    dsimp only [f]
    positivity
  have hgpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ g t :=
    hkpos.mono fun _ ht => mul_nonneg hC ht
  have hb := SublinearMomentGronwall.moment_bound hT hm hm0 hq hf hg hfpos hgpos hrate
  have hHi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hH
  have hki' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hk
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) T := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2
  have hHsmall : (∫ s in 0..t, H s) ≤ H0 :=
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (hHpos.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))) hHi').trans hHi
  have hksmall : (∫ s in 0..t, k s) ≤ K :=
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (hkpos.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))) hki').trans hki
  have hfint : (∫ s in 0..t, f s) = C * η * (t + η * ∫ s in 0..t, H s) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const ((hHi'.mono_set hsub).const_mul η),
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hfbound : (∫ s in 0..t, f s) ≤ C * (1 + H0) * (η * (1 + spre + t)) := by
    rw [hfint]
    have hHH := mul_le_mul_of_nonneg_left hHsmall hη.le
    have hηH := mul_le_mul_of_nonneg_right hη1 hH0
    have hnum : t + η * (∫ s in 0..t, H s) ≤ (1 + H0) * (1 + spre + t) := by
      nlinarith [mul_nonneg hH0 hpre, mul_nonneg hH0 ht.1]
    have hp := mul_le_mul_of_nonneg_left hnum (mul_nonneg hC hη.le)
    nlinarith
  have hbase : m 0 ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * ∫ s in 0..t, f s ≤
      (Cinit + C * (1 + H0) / 8) * (η * (1 + spre + t)) := by
    have hstart : Cinit * η * (1 + spre) ≤ Cinit * (η * (1 + spre + t)) := by
      nlinarith [mul_nonneg (mul_nonneg hCinit hη.le) ht.1]
    nlinarith
  have hfint0 : 0 ≤ ∫ s in 0..t, f s :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hfpos.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  have hpow := pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg (hm0 0 ⟨le_rfl, hT⟩) _) (by positivity)) hbase 8
  have he : Real.exp (∫ s in 0..t, g s) ≤ Real.exp (C * K) := by
    rw [intervalIntegral.integral_const_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hksmall hC)
  calc
    m t ≤ _ := hb t ht
    _ ≤ ((Cinit + C * (1 + H0) / 8) * (η * (1 + spre + t))) ^ 8 * Real.exp (C * K) :=
      mul_le_mul hpow he (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow]; dsimp only [scaleConstant]; ring

end EulerLean.Patch.IntegratedMomentScale
