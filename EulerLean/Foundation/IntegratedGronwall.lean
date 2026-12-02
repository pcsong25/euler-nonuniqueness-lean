import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gronwall with an actual integrable time-dependent cost

For a genuine AC real curve and an actual a.e. differential bound, a
primitive of the absolute derivative supplies the majorant. Its actual
integrating factor is AC and has the proved a.e. derivative. True AC FTC
and absolute integrability precede comparison. Only the integral of the
nonnegative cost enters the bound; no constant-in-time cost bound is used.
-/

noncomputable section

namespace EulerLean.IntegratedGronwall

open Set Filter MeasureTheory
open scoped Topology NNReal

theorem absolutelyContinuous_comp_lipschitzOn {F : Type*} [PseudoMetricSpace F]
    {f : ℝ → F} {g : F → ℝ} {A : Set F} {a b : ℝ} {L : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : LipschitzOnWith L g A)
    (hmap : MapsTo f (uIcc a b) A) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf (ε / (L + 1)) (by positivity)
  refine ⟨δ, hδ, fun B hB hlen => ?_⟩
  have hsum := hbound B hB hlen
  calc
    _ ≤ (L : ℝ) * ∑ i ∈ Finset.range B.1, dist (f (B.2 i).1) (f (B.2 i).2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hg.dist_le_mul _ (hmap (hB.1 i hi).1) _ (hmap (hB.1 i hi).2)
    _ ≤ (L : ℝ) * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hsum.le L.coe_nonneg
    _ < (L + 1 : ℝ) * (ε / (L + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- The exponential is Lipschitz on the actual compact image bound,
which proves genuine AC composition without a global exponential bound. -/
theorem absolutelyContinuous_exp {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨L, hL⟩ := (Real.contDiff_exp : ContDiff ℝ (⊤ : ℕ∞) Real.exp).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : ℝ) M) (isCompact_closedBall 0 M)
  apply absolutelyContinuous_comp_lipschitzOn hf hL
  intro t ht
  simpa only [Metric.mem_closedBall, dist_zero_right] using hM t ht

theorem ae_hasDerivAt_primitive {f : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hf : IntervalIntegrable f volume 0 S) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt (fun x => ∫ s in 0..x, f s) (f t) t := by
  filter_upwards [hf.ae_hasDerivAt_integral.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with t ht htmem
  exact ht (by simpa only [uIcc_of_le hS] using Ioo_subset_Icc_self htmem) 0 (by simp)

/-- Actual integrable-cost Gronwall in the conservative source form.
The differential inequality and absolute continuity are the inputs; the
integral inequality and integrating-factor estimate are proved. -/
theorem abs_le_integrated_cost {Q k : ℝ → ℝ} {S a b : ℝ}
    (hS : 0 ≤ S) (hQ : AbsolutelyContinuousOnInterval Q 0 S)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hkpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ k t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      |deriv Q t| ≤ k t * (a + b * |Q t|)) :
    ∀ t ∈ Icc (0 : ℝ) S,
      |Q t| ≤ (|Q 0| + a * ∫ s in 0..t, k s) * Real.exp (b * ∫ s in 0..t, k s) := by
  let K : ℝ → ℝ := fun t => ∫ s in 0..t, k s
  let F : ℝ → ℝ := fun t => |Q 0| + ∫ s in 0..t, ‖deriv Q s‖
  let H : ℝ → ℝ := fun t => F t * Real.exp (-b * K t)
  have hki : IntervalIntegrable k volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hk
  have hqi : IntervalIntegrable (deriv Q) volume 0 S := hQ.intervalIntegrable_deriv
  have hKac : AbsolutelyContinuousOnInterval K 0 S :=
    hki.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hFac : AbsolutelyContinuousOnInterval F 0 S :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => |Q 0|)).contDiffOn.absolutelyContinuousOnInterval.add
      (hqi.norm.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hHac : AbsolutelyContinuousOnInterval H 0 S :=
    hFac.fun_mul (absolutelyContinuous_exp (hKac.const_mul (-b)))
  have hKpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : 0 ≤ K t :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hkpos.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  have hmajor (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : |Q t| ≤ F t := by
    have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) S := by
      simpa only [uIcc_of_le ht.1, uIcc_of_le hS] using Icc_subset_Icc le_rfl ht.2
    have hFTC := (hQ.mono hsub).integral_deriv_eq_sub
    have heq : Q t = Q 0 + ∫ s in 0..t, deriv Q s := by linarith
    change |Q t| ≤ |Q 0| + ∫ s in 0..t, ‖deriv Q s‖
    rw [heq, ← Real.norm_eq_abs, ← Real.norm_eq_abs (Q 0)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
  have hKd := ae_hasDerivAt_primitive hS hki
  have hFd := ae_hasDerivAt_primitive hS hqi.norm
  have hderivBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), deriv H t ≤ a * k t := by
    filter_upwards [hKd, hFd, hbound,
      hkpos.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hkt hft hqt hk0 ht
    have ht' : t ∈ Icc (0 : ℝ) S := Ioo_subset_Icc_self ht
    have hd : HasDerivAt H (‖deriv Q t‖ * Real.exp (-b * K t) +
        F t * (Real.exp (-b * K t) * (-b * k t))) t := by
      convert! (hft.const_add |Q 0|).mul ((hkt.const_mul (-b)).exp) using 1
    rw [hd.deriv]
    have hqF : ‖deriv Q t‖ ≤ k t * (a + b * F t) := by
      rw [Real.norm_eq_abs]
      exact hqt.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmajor t ht') hb)) hk0)
    have hE : Real.exp (-b * K t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (hKpos t ht'))
    have hqEF := mul_le_mul_of_nonneg_right hqF (Real.exp_pos (-b * K t)).le
    have hak := mul_le_mul_of_nonneg_right hE (mul_nonneg ha hk0)
    nlinarith
  have hderivBound' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), deriv H t ≤ a * k t := by
    have htime : (volume : Measure ℝ).restrict (Ioo 0 S) = (volume : Measure ℝ).restrict (Icc 0 S) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [htime] at hderivBound
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) S := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hS] using Icc_subset_Icc le_rfl ht.2
  have hkSmall : IntervalIntegrable k volume 0 t := hki.mono_set hsub
  have hHSmall := (hHac.mono hsub).intervalIntegrable_deriv
  have hcomp := intervalIntegral.integral_mono_ae_restrict ht.1 hHSmall (hkSmall.const_mul a)
    (hderivBound'.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  rw [(hHac.mono hsub).integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hcomp
  have hH0 : H 0 = |Q 0| := by simp only [H, F, K, intervalIntegral.integral_same,
    add_zero, mul_zero, Real.exp_zero, mul_one]
  rw [hH0] at hcomp
  have hHbound : H t ≤ |Q 0| + a * K t := by linarith
  have hFbound : F t ≤ (|Q 0| + a * K t) * Real.exp (b * K t) := by
    change F t * Real.exp (-b * K t) ≤ _ at hHbound
    rw [show -b * K t = -(b * K t) by ring, Real.exp_neg, ← div_eq_mul_inv] at hHbound
    exact (div_le_iff₀ (Real.exp_pos (b * K t))).mp hHbound
  exact (hmajor t ht).trans hFbound

/-- A proved actual a.e. derivative may be supplied under its natural
name. Its temporal integrability is derived from AC and derivative equality. -/
theorem abs_le_integrated_cost_of_hasDerivAt {Q q k : ℝ → ℝ} {S a b : ℝ}
    (hS : 0 ≤ S) (hQ : AbsolutelyContinuousOnInterval Q 0 S)
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt Q (q t) t)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hkpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ k t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      |q t| ≤ k t * (a + b * |Q t|)) :
    Integrable q ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ t ∈ Icc (0 : ℝ) S,
        |Q t| ≤ (|Q 0| + a * ∫ s in 0..t, k s) * Real.exp (b * ∫ s in 0..t, k s) := by
  have he : deriv Q =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 S)] q := hq.mono fun _ ht => ht.deriv
  have he' : deriv Q =ᵐ[(volume : Measure ℝ).restrict (Icc 0 S)] q := by
    have htime : (volume : Measure ℝ).restrict (Ioo 0 S) = (volume : Measure ℝ).restrict (Icc 0 S) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [htime] at he
  refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hQ.intervalIntegrable_deriv).congr he',
    abs_le_integrated_cost hS hQ hk hkpos ha hb ?_⟩
  filter_upwards [he, hbound] with t ht hbnd
  rwa [ht]

end EulerLean.IntegratedGronwall
