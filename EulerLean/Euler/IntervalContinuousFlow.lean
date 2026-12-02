import EulerLean.Euler.IntervalFlow
import EulerLean.Euler.OsgoodFlowContinuity

/-!
# Actual continuous all-label representatives on a positive physical interval

The original velocity is normalized as the ENTIRE field T*u(T*s,x).
The proved Osgood construction then supplies genuine C1 trajectories,
jointly continuous forward/inverse maps and pointwise inverses on [0,T].
Actual AC/ODE uniqueness identifies the given interval RLF on ONE conull
set of labels before all physical times. Its genuine measure preservation
and exact transport transfer to the continuous representative.

This is prescribed-field analysis. Joint continuity, bounded speed and
an actual Osgood modulus are honest field hypotheses. No arbitrary-time
Euler construction, divergence-free theorem, or support estimate is
asserted by this module.
-/

noncomputable section
namespace EulerLean.Euler.IntervalContinuousFlow

open Set Filter MeasureTheory
open scoped Topology

def twoTimeFlow (T : ℝ) (u : ℝ → Plane → Plane) (t s : ℝ) (x : Plane) : Plane :=
  Osgood.twoTimeFlow (Flow.normalizedVelocity T u) (t / T) (s / T) x

def forward (T : ℝ) (u : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  twoTimeFlow T u t 0 x

def inverse (T : ℝ) (u : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  twoTimeFlow T u 0 t x

theorem normalized_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    t / T ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩

theorem normalized_continuous {T : ℝ} (hT : 0 < T) {u : ℝ → Plane → Plane}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (Flow.normalizedVelocity T u)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hc : Continuous (fun p : ℝ × Plane => (T * p.1, p.2)) := by fun_prop
  apply (hu.comp hc.continuousOn (fun p hp => ⟨?_, mem_univ _⟩)).const_smul T
  exact ⟨mul_nonneg hT.le hp.1.1, by nlinarith [hp.1.2]⟩

theorem normalized_speed {T U : ℝ} (hT : 0 < T) {u : ℝ → Plane → Plane}
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖Flow.normalizedVelocity T u t x‖ ≤ T * U := by
  intro t ht x
  have hm : T * t ∈ Icc (0 : ℝ) T := ⟨mul_nonneg hT.le ht.1, by nlinarith [ht.2]⟩
  simpa only [Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le] using
    mul_le_mul_of_nonneg_left (hs (T * t) hm x) hT.le

theorem normalized_modulus {T A C : ℝ} (hT : 0 < T) {u : ℝ → Plane → Plane}
    (hm : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖u t x - u t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖Flow.normalizedVelocity T u t x - Flow.normalizedVelocity T u t y‖ ≤
        (T * C) * Osgood.osgoodModulus A ‖x - y‖ := by
  intro t ht x y hxy
  have hp : T * t ∈ Icc (0 : ℝ) T := ⟨mul_nonneg hT.le ht.1, by nlinarith [ht.2]⟩
  simpa only [Flow.normalizedVelocity, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hT.le, mul_assoc] using
      mul_le_mul_of_nonneg_left (hm (T * t) hp x y hxy) hT.le

/-- Genuine AC/AE-ODE trajectories obey prescribed-field Osgood
uniqueness. Their separation bound is derived from bounded speed. -/
theorem ac_trajectories_unique {T U A C : ℝ} {u : ℝ → Plane → Plane}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U * T ≤ A)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖u t x - u t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
    {a b : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hb : AbsolutelyContinuousOnInterval b 0 T) (hinit : a 0 = b 0)
    (haode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt a (u t (a t)) t)
    (hbode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt b (u t (b t)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, a t = b t := by
  have hdisplacement (f : ℝ → Plane) (hf : AbsolutelyContinuousOnInterval f 0 T)
      (hode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (u t (f t)) t)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t - f 0‖ ≤ U * t := by
    have hac := hf.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
    have hd : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
        HasDerivAt f (u s (f s)) s ∧ ‖u s (f s)‖ ≤ U := by
      filter_upwards [hode.filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo le_rfl ht.2) le_rfl)), ae_restrict_mem measurableSet_Ioo] with s hs hst
      exact ⟨hs, hspeed s ⟨hst.1.le, hst.2.le.trans ht.2⟩ _⟩
    simpa only [sub_zero] using Flow.norm_sub_le_of_ac_ae_hasDerivAt ht.1 hU hac hd
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖a t - b t‖ ≤ A := by
    have hd1 := hdisplacement a ha haode t ht
    have hd2 := hdisplacement b hb hbode t ht
    have heq : a t - b t = (a t - a 0) - (b t - b 0) := by rw [hinit]; abel
    rw [heq]
    exact (norm_sub_le _ _).trans ((add_le_add hd1 hd2).trans (by nlinarith [ht.2]))
  have heq := Osgood.eq_zero_of_ac_ae_norm_deriv_le_osgood hT hA hC (ha.sub hb)
    (sub_eq_zero.mpr hinit) hbound (v := fun t => u t (a t) - u t (b t))
  have hode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (fun s => a s - b s) (u t (a t) - u t (b t)) t ∧
        ‖u t (a t) - u t (b t)‖ ≤ C * Osgood.osgoodModulus A ‖a t - b t‖ := by
    filter_upwards [haode, hbode, ae_restrict_mem measurableSet_Ioo] with t hta htb htm
    have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
    exact ⟨hta.sub htb, hmod t ht _ _ (hbound t ht)⟩
  exact fun t ht => sub_eq_zero.mp (heq hode t ht)

section Field

variable {T U A C : ℝ} {u : ℝ → Plane → Plane}
  (hT : 0 < T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
  (hrange : 1 + 2 * U * T ≤ A)
  (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
  (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
  (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
    ‖u t x - u t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)

include hT hU hA hC hrange hu hspeed hmod

theorem contDiff_forward (x : Plane) : ContDiff ℝ 1 (fun t => forward T u t x) := by
  have hc := Osgood.twoTimeFlow_contDiff (mul_nonneg hT.le hU) hA (mul_nonneg hT.le hC)
    (by nlinarith : 2 * (T * U) ≤ A) (normalized_continuous hT hu)
    (normalized_speed hT hspeed) (normalized_modulus hT hmod) (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) x
  simpa only [forward, twoTimeFlow, zero_div, Function.comp_def, id_eq] using hc.comp (contDiff_id.div_const T)

theorem forward_zero (x : Plane) : forward T u 0 x = x := by
  exact Osgood.twoTimeFlow_diag (mul_nonneg hT.le hU) hA (mul_nonneg hT.le hC)
    (by nlinarith : 2 * (T * U) ≤ A) (normalized_continuous hT hu)
    (normalized_speed hT hspeed) (normalized_modulus hT hmod)
    (by norm_num [zero_div] : (0 : ℝ) / T ∈ Icc (0 : ℝ) 1) x

theorem hasDerivAt_forward {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
    HasDerivAt (fun s => forward T u s x) (u t (forward T u t x)) t := by
  have hd := Osgood.twoTimeFlow_hasDerivAt (mul_nonneg hT.le hU) hA (mul_nonneg hT.le hC)
    (by nlinarith : 2 * (T * U) ≤ A) (normalized_continuous hT hu)
    (normalized_speed hT hspeed) (normalized_modulus hT hmod)
    (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (normalized_mem hT ht) x
  have he : T * (t / T) = t := mul_div_cancel₀ t hT.ne'
  simpa only [forward, twoTimeFlow, zero_div, Flow.normalizedVelocity, he,
    one_div, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, Function.comp_def, id_eq] using
      hd.scomp t ((hasDerivAt_id t).div_const T)

theorem norm_deriv_forward_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
    ‖deriv (fun s => forward T u s x) t‖ ≤ U := by
  rw [(hasDerivAt_forward hT hU hA hC hrange hu hspeed hmod ht x).deriv]
  exact hspeed t ht _

theorem continuous_forward_inverse :
    Continuous (fun p : Icc (0 : ℝ) T × Plane => forward T u p.1 p.2) ∧
      Continuous (fun p : Icc (0 : ℝ) T × Plane => inverse T u p.1 p.2) := by
  have hc := Osgood.continuous_forward_inverse (mul_nonneg hT.le hU) hA (mul_nonneg hT.le hC)
    (by nlinarith : 1 + 2 * (T * U) ≤ A) (normalized_continuous hT hu)
    (normalized_speed hT hspeed) (normalized_modulus hT hmod)
  let f : Icc (0 : ℝ) T × Plane → Icc (0 : ℝ) 1 × Plane :=
    fun p => (⟨p.1 / T, normalized_mem hT p.1.property⟩, p.2)
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_fst).div_const T).subtype_mk _ |>.prodMk continuous_snd
  exact ⟨by simpa only [forward, twoTimeFlow, zero_div, Function.comp_def, f] using hc.1.comp hf,
    by simpa only [inverse, twoTimeFlow, zero_div, Function.comp_def, f] using hc.2.comp hf⟩

theorem inverse_identities {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
    inverse T u t (forward T u t x) = x ∧ forward T u t (inverse T u t x) = x := by
  simpa only [forward, inverse, twoTimeFlow, zero_div] using
    Osgood.twoTimeFlow_inverse (mul_nonneg hT.le hU) hA (mul_nonneg hT.le hC)
      (by nlinarith : 2 * (T * U) ≤ A) (normalized_continuous hT hu)
      (normalized_speed hT hspeed) (normalized_modulus hT hmod)
      (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (normalized_mem hT ht) x

theorem displacement_forward {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
    ‖forward T u t x - x‖ ≤ U * t := by
  have hd := Osgood.classical_trajectory_displacement hU hspeed
    (contDiff_forward hT hU hA hC hrange hu hspeed hmod x)
    (fun s hs => hasDerivAt_forward hT hU hA hC hrange hu hspeed hmod hs x)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT.le⟩) ht
  simpa only [forward_zero hT hU hA hC hrange hu hspeed hmod x, sub_zero,
    abs_of_nonneg ht.1] using hd

/-- ONE conull label set identifies the original RLF at ALL physical
times, using actual AC/ODE uniqueness rather than pointwise regularity
of the arbitrary given representative. -/
theorem flow_eq_forward {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) T, X t x = forward T u t x := by
  filter_upwards [hflow.trajectories] with x hx
  apply ac_trajectories_unique hT.le hU hA hC (by linarith) hspeed hmod hx.1
    (contDiff_forward hT hU hA hC hrange hu hspeed hmod x).contDiffOn.absolutelyContinuousOnInterval
    (hx.2.1.trans (forward_zero hT hU hA hC hrange hu hspeed hmod x).symm) hx.2.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hasDerivAt_forward hT hU hA hC hrange hu hspeed hmod (Ioo_subset_Icc_self ht) x

/-- Actual measure preservation transfers through the proved per-time
AE equality and genuine continuity of the constructed map. -/
theorem measurePreserving_forward {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MeasurePreserving (forward T u t) (volume : Measure Plane) volume := by
  have hc := (continuous_forward_inverse hT hU hA hC hrange hu hspeed hmod).1
  have hm : Measurable (forward T u t) :=
    (hc.comp (show Continuous (fun x : Plane => ((⟨t, ht⟩ : Icc (0 : ℝ) T), x)) by fun_prop)).measurable
  have heq : X t =ᵐ[volume] forward T u t :=
    (flow_eq_forward hT hU hA hC hrange hu hspeed hmod hflow).mono (fun _ hx => hx t ht)
  refine ⟨hm, ?_⟩
  exact (Measure.map_congr heq.symm).trans (hflow.inverse_at t ht).measurePreserving.map_eq

theorem regularLagrangianFlow {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y) :
    Flow.IsInvertibleRegularLagrangianFlowOn T u (forward T u) (inverse T u) := by
  have hc := continuous_forward_inverse hT hU hA hC hrange hu hspeed hmod
  refine ⟨hc.1.measurable, ?_, Eventually.of_forall ?_⟩
  · intro t ht
    refine ⟨measurePreserving_forward hT hU hA hC hrange hu hspeed hmod hflow ht,
      (hc.2.comp (show Continuous (fun x : Plane => ((⟨t, ht⟩ : Icc (0 : ℝ) T), x)) by fun_prop)).measurable,
      Eventually.of_forall (fun x => (inverse_identities hT hU hA hC hrange hu hspeed hmod ht x).1),
      Eventually.of_forall (fun x => (inverse_identities hT hU hA hC hrange hu hspeed hmod ht x).2)⟩
  · intro x
    refine ⟨(contDiff_forward hT hU hA hC hrange hu hspeed hmod x).contDiffOn.absolutelyContinuousOnInterval,
      forward_zero hT hU hA hC hrange hu hspeed hmod x, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hasDerivAt_forward hT hU hA hC hrange hu hspeed hmod (Ioo_subset_Icc_self ht) x

theorem exactTransport_forward {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {w : ℝ → Plane → ℝ} {w₀ : Plane → ℝ} (ht : Flow.ExactTransportOn T w w₀ X) :
    Flow.ExactTransportOn T w w₀ (forward T u) := by
  intro t htm
  filter_upwards [ht t htm, flow_eq_forward hT hU hA hC hrange hu hspeed hmod hflow] with x hx heq
  rw [← heq t htm]
  exact hx

/-- Inverse equality is per-time AE, obtained using the given inverse
MP and the new pointwise inverse identities. No inverse convergence or
common-in-time inverse null set is required. -/
theorem inverse_eq_inverse {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Y t =ᵐ[volume] inverse T u t := by
  have hi := hflow.inverse_at t ht
  filter_upwards [hi.inverse_measurePreserving.quasiMeasurePreserving.ae
    (flow_eq_forward hT hU hA hC hrange hu hspeed hmod hflow), hi.right_inverse_ae] with x heq hright
  have hforward : forward T u t (Y t x) = x := (heq t ht).symm.trans hright
  have hleft := (inverse_identities hT hU hA hC hrange hu hspeed hmod ht (Y t x)).1
  rw [hforward] at hleft
  exact hleft.symm

end Field

end EulerLean.Euler.IntervalContinuousFlow
