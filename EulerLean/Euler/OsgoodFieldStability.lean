import EulerLean.Euler.OsgoodStability

/-!
# Actual trajectory stability under a perturbation of the prescribed field

The error between two different fields is retained in the genuine derivative
and FTC estimate. A common bounded-speed estimate controls the range, while
only the limiting field needs the Osgood modulus. The scalar comparison then
chooses one error threshold before all fields, curves and times. This does
not assume trajectory convergence or nonlinear Euler existence.
-/

noncomputable section

namespace EulerLean.Euler.Osgood

open Set Filter MeasureTheory
open scoped Topology

theorem classical_distance_fields_osgood_integral
    {F G : ℝ → Plane → Plane} {T U A C δ : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hδ₀ : 0 ≤ δ)
    (hrange : 1 + 2 * U ≤ A)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ U)
    (hGspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G t x‖ ≤ U)
    (herror : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G t x - F t x‖ ≤ δ)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    {a b : ℝ → Plane} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (haode : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt a (G t (a t)) t)
    (hbode : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt b (F t (b t)) t)
    (hδ : ‖a 0 - b 0‖ ≤ 1) :
    let w := runningNorm (fun t ↦ a t - b t)
    MonotoneOn w (Icc 0 T) ∧ (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t ∧ w t ≤ A) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        w t ≤ ‖a 0 - b 0‖ + δ + C * ∫ s in (0 : ℝ)..t, osgoodModulus A (w s) := by
  let f : ℝ → Plane := fun t ↦ a t - b t
  let w := runningNorm f
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t‖ ≤ A := by
    have hda := classical_trajectory_displacement hU hGspeed ha haode ⟨le_rfl, hT⟩ ht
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
      ‖f t‖ ≤ ‖a 0 - b 0‖ + δ + C * ∫ s in (0 : ℝ)..t, osgoodModulus A (w s) := by
    have hv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
        HasDerivAt f (G s (a s) - F s (b s)) s ∧
          ‖G s (a s) - F s (b s)‖ ≤ δ + C * osgoodModulus A (w s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      refine ⟨(haode s hsT).sub (hbode s hsT), ?_⟩
      have hdecomp : G s (a s) - F s (b s) =
          (G s (a s) - F s (a s)) + (F s (a s) - F s (b s)) := by abel
      rw [hdecomp]
      apply (norm_add_le _ _).trans
      apply add_le_add (herror s hsT _)
      exact (hmod s hsT _ _ (hbound s hsT)).trans
        (mul_le_mul_of_nonneg_left (monotoneOn_osgoodModulus hA
          ⟨norm_nonneg _, hbound s hsT⟩ (hwbound s hsT) (hnorm s hsT)) hC)
    have hFTC := norm_sub_le_integral_of_ac_ae_hasDerivAt ht.1
      (ha.sub hb).contDiffOn.absolutelyContinuousOnInterval (intervalIntegrable_const.add ((hint ht).const_mul C))
      (fun s hs ↦ add_nonneg hδ₀ (mul_nonneg hC (hnonneg s ⟨hs.1, hs.2.trans ht.2⟩))) hv
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hint ht).const_mul C),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hFTC
    have hδt : δ * t ≤ δ := mul_le_of_le_one_right hδ₀ (ht.2.trans hT1)
    simp only [sub_zero, smul_eq_mul] at hFTC
    have htri := norm_add_le (f t - f 0) (f 0)
    rw [sub_add_cancel] at htri
    change ‖f t‖ ≤ ‖f 0‖ + δ + _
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


/-- One positive error threshold controls all genuine classical trajectories
of two prescribed fields. It precedes the fields, curves and terminal times;
no modulus is required of the approximating field. -/
theorem exists_classical_field_stability_threshold {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 1 + 2 * U ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {F G : ℝ → Plane → Plane} {T δ : ℝ}, 0 ≤ T → T ≤ 1 → 0 ≤ δ →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ U) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G t x‖ ≤ U) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G t x - F t x‖ ≤ δ) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
        ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖) →
      ∀ {a b : ℝ → Plane}, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt a (G t (a t)) t) →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt b (F t (b t)) t) →
      ‖a 0 - b 0‖ + δ ≤ η → ∀ t ∈ Icc (0 : ℝ) T, ‖a t - b t‖ < ε := by
  obtain ⟨η, hη, hthreshold⟩ := exists_perturbed_osgood_threshold (T₀ := 1) hA hC hε
  refine ⟨min 1 η, lt_min zero_lt_one hη, ?_⟩
  intro F G T δ hT hT1 hδ hspeed hGspeed herror hmod a b ha hb haode hbode hsmall
  have hinit : ‖a 0 - b 0‖ ≤ 1 := by linarith [hsmall.trans (min_le_left 1 η)]
  obtain ⟨hw, hbounds, hineq⟩ := classical_distance_fields_osgood_integral
    hT hT1 hU hA hC hδ hrange hspeed hGspeed herror hmod ha hb haode hbode hinit
  have hbound := hthreshold hT hT1 hw (fun t ht => (hbounds t ht).1)
    (fun t ht => (hbounds t ht).2) hineq (hsmall.trans (min_le_right _ _))
  intro t ht
  have hc : Continuous (fun s => ‖a s - b s‖) := (ha.continuous.sub hb.continuous).norm
  exact (le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn)
    (mem_image_of_mem _ ⟨ht.1, le_rfl⟩)).trans_lt (hbound t ht)

end EulerLean.Euler.Osgood
