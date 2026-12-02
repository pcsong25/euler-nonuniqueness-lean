import EulerLean.Euler.OsgoodFieldStability

/-!
# Forward and backward stability of actual prescribed-field trajectories

A single threshold precedes both fields, the physical anchor, labels and
terminal times. The transformed backward equation has the required minus
sign. Uniform approximation of actual fields will therefore control their
constructed two-time maps, including the inverse maps.
-/

noncomputable section

namespace EulerLean.Euler.Osgood

open Set Filter MeasureTheory
open scoped Topology

theorem exists_classical_field_anchor_threshold {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 1 + 2 * U ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {F G : ℝ → Plane → Plane} {δ : ℝ}, 0 ≤ δ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖G t x‖ ≤ U) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖G t x - F t x‖ ≤ δ) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
        ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖) →
      ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {a b : ℝ → Plane},
      ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (G t (a t)) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt b (F t (b t)) t) →
      ‖a s - b s‖ + δ ≤ η → ∀ t ∈ Icc (0 : ℝ) 1, ‖a t - b t‖ < ε := by
  obtain ⟨η, hη, hstable⟩ := exists_classical_field_stability_threshold hU hA hC hrange hε
  refine ⟨η, hη, ?_⟩
  intro F G δ hδ hspeed hGspeed herror hmod s hs a b ha hb haode hbode hxy
  have hplus (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - s)) : s + r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hr.1, hr.2, hs.1]
  have hminus (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) : s - r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hr.1, hr.2, hs.2]
  have hdp (v : ℝ → Plane → Plane) (u : ℝ → Plane)
      (hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt u (v r (u r)) r)
      (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - s)) :
      HasDerivAt (fun q => u (s + q)) (v (s + r) (u (s + r))) r := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hd (s + r) (hplus r hr)).scomp r ((hasDerivAt_id r).const_add s)
  have hdm (v : ℝ → Plane → Plane) (u : ℝ → Plane)
      (hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt u (v r (u r)) r)
      (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) :
      HasDerivAt (fun q => u (s - q)) (-v (s - r) (u (s - r))) r := by
    simpa only [Function.comp_def, id_eq, neg_one_smul] using
      (hd (s - r) (hminus r hr)).scomp r ((hasDerivAt_id r).const_sub s)
  have hp := hstable (F := fun r z => F (s + r) z) (G := fun r z => G (s + r) z)
    (T := 1 - s) (δ := δ) (by linarith [hs.2]) (by linarith [hs.1]) hδ
    (fun r hr z => hspeed _ (hplus r hr) z)
    (fun r hr z => hGspeed _ (hplus r hr) z)
    (fun r hr z => herror _ (hplus r hr) z)
    (fun r hr z w hzw => hmod _ (hplus r hr) z w hzw)
    (ha.comp (contDiff_const.add contDiff_id)) (hb.comp (contDiff_const.add contDiff_id))
    (hdp G a haode) (hdp F b hbode)
    (by simpa only [Function.comp_def, id_eq, add_zero] using hxy)
  have hm := hstable (F := fun r z => -F (s - r) z) (G := fun r z => -G (s - r) z)
    (T := s) (δ := δ) hs.1 hs.2 hδ
    (fun r hr z => by simpa only [norm_neg] using hspeed _ (hminus r hr) z)
    (fun r hr z => by simpa only [norm_neg] using hGspeed _ (hminus r hr) z)
    (fun r hr z => by rw [neg_sub_neg, norm_sub_rev]; exact herror _ (hminus r hr) z)
    (fun r hr z w hzw => by rw [neg_sub_neg, norm_sub_rev]; exact hmod _ (hminus r hr) z w hzw)
    (ha.comp (contDiff_const.sub contDiff_id)) (hb.comp (contDiff_const.sub contDiff_id))
    (hdm G a haode) (hdm F b hbode)
    (by simpa only [Function.comp_def, id_eq, sub_zero] using hxy)
  intro t ht
  rcases le_total s t with hst | hts
  · have hr : t - s ∈ Icc (0 : ℝ) (1 - s) := by constructor <;> linarith [ht.2]
    simpa only [Function.comp_def, id_eq, show s + (t - s) = t by ring] using hp (t - s) hr
  · have hr : s - t ∈ Icc (0 : ℝ) s := by constructor <;> linarith [ht.1]
    simpa only [Function.comp_def, id_eq, sub_sub_cancel] using hm (s - t) hr


/-- Actual uniform approximation of the fields yields uniform convergence
of their constructed maps over all labels and both physical times. The
modulus and speed constants are fixed before the approximation index. -/
theorem tendstoUniformlyOn_twoTimeFlow_fields
    {F : ℝ → Plane → Plane} {Fn : ℕ → ℝ → Plane → Plane} {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 1 + 2 * U ≤ A)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hFn : ∀ n, ContinuousOn (Function.uncurry (Fn n)) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
    (hspeedn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖Fn n t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    (hmodn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖Fn n t x - Fn n t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    (hconv : TendstoUniformlyOn (fun n (p : ℝ × Plane) => Fn n p.1 p.2)
      (Function.uncurry F) atTop (Icc (0 : ℝ) 1 ×ˢ univ)) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ × Plane) => twoTimeFlow (Fn n) p.1 p.2.1 p.2.2)
      (fun p => twoTimeFlow F p.1 p.2.1 p.2.2) atTop
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  have hbasic : 2 * U ≤ A := by linarith
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hstable⟩ := exists_classical_field_anchor_threshold hU hA hC hrange hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) η hη] with n hn p hp
  have herror (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖Fn n t x - F t x‖ ≤ η := by
    have h := hn (t, x) ⟨ht, mem_univ _⟩
    simpa only [Function.uncurry_apply_pair, dist_eq_norm, norm_sub_rev] using h.le
  have hinit : ‖twoTimeFlow (Fn n) p.2.1 p.2.1 p.2.2 -
      twoTimeFlow F p.2.1 p.2.1 p.2.2‖ + η ≤ η := by
    rw [twoTimeFlow_diag hU hA hC hbasic (hFn n) (hspeedn n) (hmodn n) hp.2.1,
      twoTimeFlow_diag hU hA hC hbasic hF hspeed hmod hp.2.1, sub_self, norm_zero, zero_add]
  have h := hstable hη.le hspeed (hspeedn n) herror hmod hp.2.1
    (twoTimeFlow_contDiff hU hA hC hbasic (hFn n) (hspeedn n) (hmodn n) hp.2.1 p.2.2)
    (twoTimeFlow_contDiff hU hA hC hbasic hF hspeed hmod hp.2.1 p.2.2)
    (fun t ht => twoTimeFlow_hasDerivAt hU hA hC hbasic
      (hFn n) (hspeedn n) (hmodn n) hp.2.1 ht p.2.2)
    (fun t ht => twoTimeFlow_hasDerivAt hU hA hC hbasic hF hspeed hmod hp.2.1 ht p.2.2)
    hinit p.1 hp.1
  simpa only [dist_eq_norm, norm_sub_rev] using h

end EulerLean.Euler.Osgood
