/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
import EulerLean.Euler.OsgoodFlow

/-!
# Actual stability for bounded Osgood fields

The perturbed scalar comparison below adapts the explicit exponential barrier
proof of `OsgoodModulus.lean`, originally from the read-only private source
`LeanPDE/PDE/Analysis/Calculus/Osgood.lean` at revision
`188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, SHA-256
`057e67ae3f48d26800df37766e90e23f16715f7e3548852c3cd3e67a4d274b91`.
The original Apache attribution is retained. The new constant initial offset
is carried through the primitive and initial barrier comparison. No private
module is imported or modified.
-/

noncomputable section

namespace EulerLean.Euler.Osgood

open Set Filter MeasureTheory
open scoped Topology

/-- A genuine perturbed Osgood integral inequality is bounded by an actual
positive barrier, with its initial offset controlled before all times. -/
theorem le_barrier_of_le_perturbed_integral
    {w : ℝ → ℝ} {A T C δ K : ℝ} (hT : 0 ≤ T) (hA : 0 < A) (hC : 0 ≤ C)
    (hw : MonotoneOn w (Icc 0 T)) (h0 : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hle : ∀ t ∈ Icc 0 T, w t ≤ A)
    (h : ∀ t ∈ Icc 0 T, w t ≤ δ + C * ∫ s in (0)..t, osgoodModulus A (w s))
    (hK : Real.exp ((C + 1) * T) ≤ K) (hδ : δ ≤ A * Real.exp (1 - K)) :
    ∀ t ∈ Icc 0 T, w t ≤ A * Real.exp (1 - K * Real.exp (-((C + 1) * t))) := by
  have hφw := monotoneOn_osgoodModulus_comp hA hw h0 hle
  have hint {a b : ℝ} := @intervalIntegrable_osgoodModulus_comp A w T a b hA hw h0 hle
  set F : ℝ → ℝ := fun t ↦ δ + C * ∫ s in (0)..t, osgoodModulus A (w s) with hF
  set ψ : ℝ → ℝ := fun r ↦ osgoodModulus A (min r A) with hψ
  have hψc : Continuous ψ :=
    (continuous_osgoodModulus hA).comp (continuous_id.min continuous_const)
  have hFcont : ContinuousOn F (Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := 0) (b := T) (f := fun s ↦ osgoodModulus A (w s))
      (by rw [uIcc_of_le hT]; exact hφw.integrableOn_isCompact isCompact_Icc)
    rw [uIcc_of_le hT] at hprim
    exact continuousOn_const.add (continuousOn_const.mul hprim)
  -- the slope of `F` from the right is at most `C ψ(F)`
  have hslope (x : ℝ) (hx : x ∈ Ico 0 T) (z : ℝ) (hz : z ∈ Ioc x T) :
      slope F x z ≤ C * ψ (F z) := by
    have hz0 : z ∈ Icc 0 T := ⟨hx.1.trans hz.1.le, hz.2⟩
    have hdiff : F z - F x = C * ∫ s in x..z, osgoodModulus A (w s) := by
      simp only [hF, add_sub_add_left_eq_sub, ← mul_sub]
      rw [intervalIntegral.integral_interval_sub_left (hint le_rfl hz0.1 hz0.2)
        (hint le_rfl hx.1 hx.2.le)]
    have hbound : (∫ s in x..z, osgoodModulus A (w s)) ≤ (z - x) * osgoodModulus A (w z) := by
      have := intervalIntegral.integral_mono_on hz.1.le (hint hx.1 hz.1.le hz.2)
        (intervalIntegrable_const (c := osgoodModulus A (w z)))
        (fun s hs ↦ hφw ⟨hx.1.trans hs.1, hs.2.trans hz.2⟩ hz0 hs.2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    have hmin : w z ≤ min (F z) A := le_min (h z hz0) (hle z hz0)
    have hwz : osgoodModulus A (w z) ≤ ψ (F z) := monotoneOn_osgoodModulus hA
      ⟨h0 z hz0, hle z hz0⟩ ⟨(h0 z hz0).trans hmin, min_le_right _ _⟩ hmin
    have hzx : 0 < z - x := sub_pos.mpr hz.1
    rw [slope_def_field, hdiff, div_le_iff₀ hzx]
    linarith [mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left hwz hzx.le)) hC]
  -- comparison with `y(t) = A exp(1 - K e^{-(C + 1) t})`
  have hcompare (K : ℝ) (hK : Real.exp ((C + 1) * T) ≤ K)
      (hδK : δ ≤ A * Real.exp (1 - K)) :
      ∀ t ∈ Icc 0 T, F t ≤ A * Real.exp (1 - K * Real.exp (-((C + 1) * t))) := by
    set y : ℝ → ℝ := fun t ↦ A * Real.exp (1 - K * Real.exp (-((C + 1) * t))) with hy
    have hyA (x : ℝ) (hx : x ≤ T) : y x ≤ A := by
      have hge : 1 ≤ K * Real.exp (-((C + 1) * x)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans hK
      exact mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr (by linarith))
    have hypos (x : ℝ) : 0 < y x := mul_pos hA (Real.exp_pos _)
    have hφy (x : ℝ) :
        osgoodModulus A (y x) = y x * (K * Real.exp (-((C + 1) * x))) := by
      have hlog : Real.log (A / y x) = K * Real.exp (-((C + 1) * x)) - 1 := by
        rw [hy, show A / (A * Real.exp (1 - K * Real.exp (-((C + 1) * x)))) =
            (Real.exp (1 - K * Real.exp (-((C + 1) * x))))⁻¹ by field_simp, Real.log_inv,
          Real.log_exp]
        ring
      rw [osgoodModulus, hlog]
      ring
    have hyd (x : ℝ) : HasDerivAt y ((C + 1) * osgoodModulus A (y x)) x := by
      have h1 : HasDerivAt (fun t ↦ -((C + 1) * t)) (-((C + 1) * 1)) x :=
        ((hasDerivAt_id' x).const_mul (C + 1)).neg
      convert! ((h1.exp.const_mul K).const_sub 1).exp.const_mul A using 1
      rw [hφy x, hy]
      ring
    intro t ht
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := fun x ↦ C * ψ (F x))
      (B := y) (B' := fun x ↦ (C + 1) * osgoodModulus A (y x)) hFcont ?_ ?_
      (fun x _ ↦ (hyd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hyd x).hasDerivWithinAt)
      ?_ ht
    · intro x hx r hr
      have hcont : ContinuousWithinAt F (Ioi x) x :=
        (hFcont x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hx)
      refine Eventually.frequently ?_
      filter_upwards [(((hψc.tendsto _).comp hcont).const_mul C).eventually_lt_const hr,
        Ioc_mem_nhdsGT hx.2] with z hz hzI using (hslope x hx z hzI).trans_lt hz
    · simpa only [hF, intervalIntegral.integral_same, mul_zero, add_zero, hy,
        neg_zero, Real.exp_zero, mul_one] using hδK
    · intro x hx hFy
      have hψF : ψ (F x) = osgoodModulus A (y x) := by
        simp only [hψ, hFy, min_eq_left (hyA x hx.2.le)]
      rw [hψF]
      linarith [osgoodModulus_pos (hypos x) (hyA x hx.2.le)]
  intro t ht
  exact (h t ht).trans (hcompare K hK hδ t ht)

/-- The actual comparison barriers tend to zero as their parameter increases. -/
theorem barrier_tendsto_zero (A C t : ℝ) :
    Tendsto (fun K : ℝ ↦ A * Real.exp (1 - K * Real.exp (-((C + 1) * t)))) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ 1
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (Real.exp_pos
      (-((C + 1) * t))))))).const_mul A
  simpa only [mul_zero, Function.comp_def, id, sub_eq_add_neg] using h

/-- One positive initial threshold controls every actual perturbed integral
inequality on every interval of length at most `T₀`. The threshold is chosen
before the curve and its initial offset. -/
theorem exists_perturbed_osgood_threshold {A C T₀ : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {T : ℝ}, 0 ≤ T → T ≤ T₀ → ∀ {w : ℝ → ℝ} {δ : ℝ},
      MonotoneOn w (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 ≤ w t) →
      (∀ t ∈ Icc 0 T, w t ≤ A) →
      (∀ t ∈ Icc 0 T, w t ≤ δ + C * ∫ s in (0)..t, osgoodModulus A (w s)) →
      δ ≤ η → ∀ t ∈ Icc 0 T, w t < ε := by
  have hsmall := (barrier_tendsto_zero A C T₀).eventually (gt_mem_nhds hε)
  obtain ⟨K, hK, hKε⟩ := ((eventually_ge_atTop (Real.exp ((C + 1) * T₀))).and hsmall).exists
  refine ⟨A * Real.exp (1 - K), by positivity, ?_⟩
  intro T hT hTT₀ w δ hw h0 hle hineq hδ t ht
  have hKT : Real.exp ((C + 1) * T) ≤ K :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTT₀ (by linarith))).trans hK
  have hbound := le_barrier_of_le_perturbed_integral hT hA hC hw h0 hle hineq hKT hδ t ht
  apply hbound.trans_lt
  apply lt_of_le_of_lt _ hKε
  have hK0 : 0 ≤ K := (Real.exp_pos _).le.trans hK
  have htT₀ : t ≤ T₀ := ht.2.trans hTT₀
  have he : Real.exp (-((C + 1) * T₀)) ≤ Real.exp (-((C + 1) * t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod := mul_le_mul_of_nonneg_left he hK0
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le

/-- The running distance of two genuine classical trajectories satisfies the
actual perturbed Osgood integral inequality. Absolute integrability follows
from its monotone bounded envelope, before scalar FTC is applied. -/
theorem classical_distance_osgood_integral
    {F : ℝ → Plane → Plane} {T U A C : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hrange : 1 + 2 * U ≤ A)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    {a b : ℝ → Plane} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (haode : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt a (F t (a t)) t)
    (hbode : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt b (F t (b t)) t)
    (hδ : ‖a 0 - b 0‖ ≤ 1) :
    let w := runningNorm (fun t ↦ a t - b t)
    MonotoneOn w (Icc 0 T) ∧ (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t ∧ w t ≤ A) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        w t ≤ ‖a 0 - b 0‖ + C * ∫ s in (0 : ℝ)..t, osgoodModulus A (w s) := by
  let f : ℝ → Plane := fun t ↦ a t - b t
  let w := runningNorm f
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t‖ ≤ A := by
    have hda := classical_trajectory_displacement hU hspeed ha haode ⟨le_rfl, hT⟩ ht
    have hdb := classical_trajectory_displacement hU hspeed hb hbode ⟨le_rfl, hT⟩ ht
    rw [sub_zero, abs_of_nonneg ht.1] at hda hdb
    have heq : f t = (a t - a 0) + (a 0 - b 0) - (b t - b 0) := by dsimp [f]; abel
    rw [heq]
    have htri := norm_sub_le ((a t - a 0) + (a 0 - b 0)) (b t - b 0)
    have hadd := norm_add_le (a t - a 0) (a 0 - b 0)
    nlinarith [mul_le_mul_of_nonneg_left (ht.2.trans hT1) hU]
  obtain ⟨hw, hwbound, hnorm⟩ := runningNorm_properties hbound
  have hφw : MonotoneOn (fun s ↦ osgoodModulus A (w s)) (Icc 0 T) :=
    fun s hs t ht hst ↦ monotoneOn_osgoodModulus hA (hwbound s hs) (hwbound t ht) (hw hs ht hst)
  have hint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable (fun s ↦ osgoodModulus A (w s)) volume 0 t := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hφw.mono (Icc_subset_Icc le_rfl ht.2)
  have hnonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ osgoodModulus A (w t) :=
    osgoodModulus_nonneg (hwbound t ht).1 (hwbound t ht).2
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖f t‖ ≤ ‖a 0 - b 0‖ + C * ∫ s in (0 : ℝ)..t, osgoodModulus A (w s) := by
    have hv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
        HasDerivAt f (F s (a s) - F s (b s)) s ∧
          ‖F s (a s) - F s (b s)‖ ≤ C * osgoodModulus A (w s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      refine ⟨(haode s hsT).sub (hbode s hsT), (hmod s hsT _ _ (hbound s hsT)).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (monotoneOn_osgoodModulus hA
        ⟨norm_nonneg _, hbound s hsT⟩ (hwbound s hsT) (hnorm s hsT)) hC
    have hFTC := norm_sub_le_integral_of_ac_ae_hasDerivAt ht.1
      (ha.sub hb).contDiffOn.absolutelyContinuousOnInterval ((hint ht).const_mul C)
      (fun s hs ↦ mul_nonneg hC (hnonneg s ⟨hs.1, hs.2.trans ht.2⟩)) hv
    rw [intervalIntegral.integral_const_mul] at hFTC
    have htri := norm_add_le (f t - f 0) (f 0)
    rw [sub_add_cancel] at htri
    change ‖f t‖ ≤ ‖f 0‖ + _
    linarith
  refine ⟨hw, hwbound, ?_⟩
  intro t ht
  apply csSup_le (show ((fun s ↦ ‖f s‖) '' Icc 0 t).Nonempty from ⟨‖f 0‖, 0, ⟨le_rfl, ht.1⟩, rfl⟩)
  rintro z ⟨s, hs, rfl⟩
  apply (hpoint s ⟨hs.1, hs.2.trans ht.2⟩).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hC
  apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 _ (hint ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hnonneg r ⟨hr.1.le, hr.2.trans ht.2⟩

/-- A single positive initial-distance threshold controls genuine trajectories
of every field with these same bounded Osgood constants. It is independent
of the trajectories and of every time interval of length at most one. -/
theorem exists_classical_stability_threshold {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 1 + 2 * U ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {F : ℝ → Plane → Plane} {T : ℝ}, 0 ≤ T → T ≤ 1 →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ U) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
        ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖) →
      ∀ {a b : ℝ → Plane}, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt a (F t (a t)) t) →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt b (F t (b t)) t) →
      ‖a 0 - b 0‖ ≤ η → ∀ t ∈ Icc (0 : ℝ) T, ‖a t - b t‖ < ε := by
  obtain ⟨η, hη, hthreshold⟩ := exists_perturbed_osgood_threshold (T₀ := 1) hA hC hε
  refine ⟨min 1 η, lt_min zero_lt_one hη, ?_⟩
  intro F T hT hT1 hspeed hmod a b ha hb haode hbode hδ
  obtain ⟨hw, hbounds, hineq⟩ := classical_distance_osgood_integral hT hT1 hU hA hC hrange
    hspeed hmod ha hb haode hbode (hδ.trans (min_le_left _ _))
  have hsmall := hthreshold hT hT1 hw (fun t ht ↦ (hbounds t ht).1)
    (fun t ht ↦ (hbounds t ht).2) hineq (hδ.trans (min_le_right _ _))
  intro t ht
  have hc : Continuous (fun s ↦ ‖a s - b s‖) := (ha.continuous.sub hb.continuous).norm
  exact (le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn)
    (mem_image_of_mem _ ⟨ht.1, le_rfl⟩)).trans_lt (hsmall t ht)

end EulerLean.Euler.Osgood
