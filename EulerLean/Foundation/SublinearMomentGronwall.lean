import EulerLean.Foundation.IntegratedGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Integrable-forcing Gronwall and the eighth-root moment estimate

Source: PDF page 79, the scalar step after (7.7). The forcing integral
stays OUTSIDE the exponential. A positive regularization makes the actual
eighth-root composition AC and justifies its chain rule through zeros of
the original moment; a genuine right-hand zero limit removes it. These
are scalar analytic implications, not a transported PDE moment estimate.
-/

noncomputable section
namespace EulerLean.SublinearMomentGronwall

open Set Filter MeasureTheory
open scoped Topology NNReal

/-- Genuine AC integrating-factor estimate with separately integrable
forcing and coefficient. There is no merging of the forcing into cost. -/
theorem linear_bound {n q f g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hn : AbsolutelyContinuousOnInterval n 0 S)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt n (q t) t)
    (hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hf0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ f t)
    (hg0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ g t)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), q t ≤ f t + g t * n t) :
    ∀ t ∈ Icc (0 : ℝ) S,
      n t ≤ (n 0 + ∫ s in 0..t, f s) * Real.exp (∫ s in 0..t, g s) := by
  let K : ℝ → ℝ := fun t => ∫ s in 0..t, g s
  let H : ℝ → ℝ := fun t => n t * Real.exp (-K t)
  have hgi : IntervalIntegrable g volume 0 S := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hg
  have hfi : IntervalIntegrable f volume 0 S := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hf
  have hKac : AbsolutelyContinuousOnInterval K 0 S :=
    hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hHac : AbsolutelyContinuousOnInterval H 0 S :=
    hn.fun_mul (IntegratedGronwall.absolutelyContinuous_exp hKac.neg)
  have hK0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : 0 ≤ K t :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hg0.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  have hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), deriv H t ≤ f t := by
    filter_upwards [hq, IntegratedGronwall.ae_hasDerivAt_primitive hS hgi, hbound,
      hf0.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hnt hkt hbt hft ht
    have hHt : HasDerivAt H (q t * Real.exp (-K t) +
        n t * (Real.exp (-K t) * (-g t))) t := by
      convert! hnt.mul hkt.neg.exp using 1
    rw [hHt.deriv]
    have hE : Real.exp (-K t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hK0 t (Ioo_subset_Icc_self ht)))
    have hh := mul_le_mul_of_nonneg_right hbt (Real.exp_pos (-K t)).le
    have hff := mul_le_mul_of_nonneg_left hE hft
    nlinarith
  have hd' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), deriv H t ≤ f t := by
    have htime : (volume : Measure ℝ).restrict (Ioo 0 S) = (volume : Measure ℝ).restrict (Icc 0 S) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [htime] at hd
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) S := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hS] using Icc_subset_Icc le_rfl ht.2
  have hcomp := intervalIntegral.integral_mono_ae_restrict ht.1 (hHac.mono hsub).intervalIntegrable_deriv
    (hfi.mono_set hsub) (hd'.filter_mono (ae_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  rw [(hHac.mono hsub).integral_deriv_eq_sub] at hcomp
  have hHzero : H 0 = n 0 := by simp only [H, K, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
  rw [hHzero] at hcomp
  have hh : H t ≤ n 0 + ∫ s in 0..t, f s := by linarith
  change n t * Real.exp (-K t) ≤ _ at hh
  rw [Real.exp_neg, ← div_eq_mul_inv] at hh
  exact (div_le_iff₀ (Real.exp_pos (K t))).mp hh

def regularizedRoot (m : ℝ → ℝ) (δ : ℝ) (t : ℝ) : ℝ := (m t + δ) ^ (1 / 8 : ℝ)

/-- The positive offset gives a genuine compact positive interval for
the root. Actual C1/Lipschitz calculus there proves AC, including when
the original nonnegative moment vanishes. -/
theorem absolutelyContinuous_regularizedRoot {m : ℝ → ℝ} {S δ : ℝ}
    (hS : 0 ≤ S) (hm : AbsolutelyContinuousOnInterval m 0 S)
    (hm0 : ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ m t) (hδ : 0 < δ) :
    AbsolutelyContinuousOnInterval (regularizedRoot m δ) 0 S := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hm.continuousOn
  have hroot : ContDiffOn ℝ 1 (fun x : ℝ => (x + δ) ^ (1 / 8 : ℝ)) (Icc 0 M) :=
    (contDiffOn_id.add contDiffOn_const).rpow_const_of_ne
      (fun x hx => (add_pos_of_nonneg_of_pos hx.1 hδ).ne')
  obtain ⟨L, hL⟩ := hroot.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  apply IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn hm hL
  intro t ht
  exact ⟨hm0 t (by simpa only [uIcc_of_le hS] using ht),
    (le_abs_self (m t)).trans (by simpa only [Real.norm_eq_abs] using hM t ht)⟩

/-- The actual positive-offset chain rule and monotonicity of powers
give the linear root bound. No strict positivity of m is assumed. -/
theorem regularizedRoot_bound {m q f g : ℝ → ℝ} {S δ : ℝ} (hS : 0 ≤ S)
    (hm : AbsolutelyContinuousOnInterval m 0 S) (hm0 : ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ m t)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt m (q t) t)
    (hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hf0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ f t)
    (hg0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ g t)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      q t ≤ f t * m t ^ (7 / 8 : ℝ) + g t * m t) (hδ : 0 < δ) :
    ∀ t ∈ Icc (0 : ℝ) S,
      regularizedRoot m δ t ≤ (regularizedRoot m δ 0 + (1 / 8 : ℝ) * ∫ s in 0..t, f s) *
        Real.exp ((1 / 8 : ℝ) * ∫ s in 0..t, g s) := by
  let qδ : ℝ → ℝ := fun t => q t * (1 / 8 : ℝ) * (m t + δ) ^ (-7 / 8 : ℝ)
  have hrootAC := absolutelyContinuous_regularizedRoot hS hm hm0 hδ
  have hrootD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt (regularizedRoot m δ) (qδ t) t := by
    filter_upwards [hq, ae_restrict_mem measurableSet_Ioo] with t ht htm
    have hp : 0 < m t + δ := add_pos_of_nonneg_of_pos (hm0 t (Ioo_subset_Icc_self htm)) hδ
    convert! (ht.add_const δ).rpow_const (p := (1 / 8 : ℝ)) (Or.inl hp.ne') using 1
    norm_num [qδ]
  have hrootBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      qδ t ≤ (1 / 8 : ℝ) * f t + ((1 / 8 : ℝ) * g t) * regularizedRoot m δ t := by
    filter_upwards [hbound,
      hf0.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      hg0.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t ht hft hgt htm
    have hmpos := hm0 t (Ioo_subset_Icc_self htm)
    have hp : 0 < m t + δ := add_pos_of_nonneg_of_pos hmpos hδ
    have hmp : m t ≤ m t + δ := le_add_of_nonneg_right hδ.le
    have hb : q t ≤ f t * (m t + δ) ^ (7 / 8 : ℝ) + g t * (m t + δ) :=
      ht.trans (add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmpos hmp (by norm_num)) hft)
        (mul_le_mul_of_nonneg_left hmp hgt))
    have hprod1 : (m t + δ) ^ (-7 / 8 : ℝ) * (m t + δ) ^ (7 / 8 : ℝ) = 1 := by
      rw [← Real.rpow_add hp]
      norm_num
    have hprod2 : (m t + δ) ^ (-7 / 8 : ℝ) * (m t + δ) = (m t + δ) ^ (1 / 8 : ℝ) := by
      calc
        _ = (m t + δ) ^ (-7 / 8 : ℝ) * (m t + δ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (m t + δ) ^ ((-7 / 8 : ℝ) + 1) := (Real.rpow_add hp _ _).symm
        _ = _ := by congr 1; norm_num
    calc
      qδ t = ((1 / 8 : ℝ) * (m t + δ) ^ (-7 / 8 : ℝ)) * q t := by dsimp only [qδ]; ring
      _ ≤ ((1 / 8 : ℝ) * (m t + δ) ^ (-7 / 8 : ℝ)) *
          (f t * (m t + δ) ^ (7 / 8 : ℝ) + g t * (m t + δ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 / 8 : ℝ) * f t * ((m t + δ) ^ (-7 / 8 : ℝ) * (m t + δ) ^ (7 / 8 : ℝ)) +
          (1 / 8 : ℝ) * g t * ((m t + δ) ^ (-7 / 8 : ℝ) * (m t + δ)) := by ring
      _ = _ := by rw [hprod1, hprod2]; dsimp only [regularizedRoot]; ring
  have hlin := linear_bound hS hrootAC hrootD (hf.const_mul (1 / 8 : ℝ)) (hg.const_mul (1 / 8 : ℝ))
    (hf0.mono fun _ ht => mul_nonneg (by norm_num) ht)
    (hg0.mono fun _ ht => mul_nonneg (by norm_num) ht) hrootBound
  intro t ht
  simpa only [intervalIntegral.integral_const_mul] using hlin t ht

/-- The actual eighth-root estimate follows by the genuine delta-down-to-
zero limit. Nonnegativity permits continuity of the root even at zero. -/
theorem eighthRoot_bound {m q f g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hm : AbsolutelyContinuousOnInterval m 0 S) (hm0 : ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ m t)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt m (q t) t)
    (hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hf0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ f t)
    (hg0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ g t)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      q t ≤ f t * m t ^ (7 / 8 : ℝ) + g t * m t) :
    ∀ t ∈ Icc (0 : ℝ) S,
      m t ^ (1 / 8 : ℝ) ≤ (m 0 ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * ∫ s in 0..t, f s) *
        Real.exp ((1 / 8 : ℝ) * ∫ s in 0..t, g s) := by
  intro t ht
  have hcont (x : ℝ) : Continuous (fun δ : ℝ => (x + δ) ^ (1 / 8 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).comp (continuous_const.add continuous_id)
  have hL : Tendsto (fun δ : ℝ => (m t + δ) ^ (1 / 8 : ℝ)) (𝓝[>] (0 : ℝ))
      (𝓝 (m t ^ (1 / 8 : ℝ))) := by
    simpa only [add_zero] using ((hcont (m t)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun δ : ℝ => ((m 0 + δ) ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * ∫ s in 0..t, f s) *
      Real.exp ((1 / 8 : ℝ) * ∫ s in 0..t, g s)) (𝓝[>] (0 : ℝ))
      (𝓝 ((m 0 ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * ∫ s in 0..t, f s) *
        Real.exp ((1 / 8 : ℝ) * ∫ s in 0..t, g s))) := by
    have hc : Continuous (fun δ : ℝ => ((m 0 + δ) ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * ∫ s in 0..t, f s) *
        Real.exp ((1 / 8 : ℝ) * ∫ s in 0..t, g s)) :=
      ((hcont (m 0)).add continuous_const).mul continuous_const
    simpa only [add_zero] using
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact regularizedRoot_bound hS hm hm0 hq hf hg hf0 hg0 hbound hδ t ht

/-- Exact source scalar moment estimate, on any nonnegative finite time
interval, retaining the forcing integral outside the exponential. -/
theorem moment_bound {m q f g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hm : AbsolutelyContinuousOnInterval m 0 S) (hm0 : ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ m t)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt m (q t) t)
    (hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hf0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ f t)
    (hg0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ g t)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      q t ≤ f t * m t ^ (7 / 8 : ℝ) + g t * m t) :
    ∀ t ∈ Icc (0 : ℝ) S,
      m t ≤ (m 0 ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * ∫ s in 0..t, f s) ^ 8 *
        Real.exp (∫ s in 0..t, g s) := by
  intro t ht
  have hb := eighthRoot_bound hS hm hm0 hq hf hg hf0 hg0 hbound t ht
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (hm0 t ht) _) hb 8
  have hroot : (m t ^ (1 / 8 : ℝ)) ^ 8 = m t := by
    simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow (n := 8) (hm0 t ht) (by norm_num)
  have he : (Real.exp ((1 / 8 : ℝ) * ∫ s in 0..t, g s)) ^ 8 = Real.exp (∫ s in 0..t, g s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hroot, mul_pow, he] at hp

end EulerLean.SublinearMomentGronwall
