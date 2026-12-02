import EulerLean.Euler.OsgoodStability

/-!
# Actual continuity of the bounded Osgood two-time maps

A positive initial-distance threshold is proved from the genuine perturbed
Osgood comparison. The threshold is uniform in labels and physical times.
The actual speed bound and cocycle then yield joint continuity in terminal
time, anchor time and label. No stability or continuity oracle is assumed.
-/

noncomputable section

namespace EulerLean.Euler.Osgood

open Set Filter MeasureTheory
open scoped Topology

section Flow

variable {F : ℝ → Plane → Plane} {U A C : ℝ}
  (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 1 + 2 * U ≤ A)
  (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ))
  (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
  (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
    ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)

include hU hA hC hrange hF hspeed hmod

/-- One positive label threshold works before all labels, anchor times and
terminal times. The actual transformed curves solve their signed ODEs. -/
theorem twoTimeFlow_label_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ x y : Plane, ‖x - y‖ ≤ η →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖twoTimeFlow F t s x - twoTimeFlow F t s y‖ < ε := by
  obtain ⟨η, hη, hstable⟩ := exists_classical_stability_threshold hU hA hC hrange hε
  have hbasic : 2 * U ≤ A := by linarith
  refine ⟨η, hη, ?_⟩
  intro s hs x y hxy
  have hc (z : Plane) := twoTimeFlow_contDiff hU hA hC hbasic hF hspeed hmod hs z
  have hd (z : Plane) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :=
    twoTimeFlow_hasDerivAt hU hA hC hbasic hF hspeed hmod hs hr z
  have hplus (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - s)) : s + r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hr.1, hr.2, hs.1]
  have hminus (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) : s - r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hr.1, hr.2, hs.2]
  have hdp (z : Plane) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - s)) :
      HasDerivAt (fun q ↦ twoTimeFlow F (s + q) s z)
        (F (s + r) (twoTimeFlow F (s + r) s z)) r := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hd z (s + r) (hplus r hr)).scomp r ((hasDerivAt_id r).const_add s)
  have hdm (z : Plane) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) :
      HasDerivAt (fun q ↦ twoTimeFlow F (s - q) s z)
        (-F (s - r) (twoTimeFlow F (s - r) s z)) r := by
    simpa only [Function.comp_def, id_eq, neg_one_smul] using
      (hd z (s - r) (hminus r hr)).scomp r ((hasDerivAt_id r).const_sub s)
  have hp := hstable (F := fun r z ↦ F (s + r) z) (T := 1 - s)
    (by linarith [hs.2]) (by linarith [hs.1])
    (fun r hr z ↦ hspeed _ (hplus r hr) z) (fun r hr z w hzw ↦ hmod _ (hplus r hr) z w hzw)
    ((hc x).comp (contDiff_const.add contDiff_id)) ((hc y).comp (contDiff_const.add contDiff_id))
    (hdp x) (hdp y)
    (by simpa only [Function.comp_def, id_eq, add_zero,
      twoTimeFlow_diag hU hA hC hbasic hF hspeed hmod hs] using hxy)
  have hm := hstable (F := fun r z ↦ -F (s - r) z) (T := s) hs.1 hs.2
    (fun r hr z ↦ by simpa only [norm_neg] using hspeed _ (hminus r hr) z)
    (fun r hr z w hzw ↦ by rw [neg_sub_neg, norm_sub_rev]; exact hmod _ (hminus r hr) z w hzw)
    ((hc x).comp (contDiff_const.sub contDiff_id)) ((hc y).comp (contDiff_const.sub contDiff_id))
    (hdm x) (hdm y)
    (by simpa only [Function.comp_def, id_eq, sub_zero,
      twoTimeFlow_diag hU hA hC hbasic hF hspeed hmod hs] using hxy)
  intro t ht
  rcases le_total s t with hst | hts
  · have hr : t - s ∈ Icc (0 : ℝ) (1 - s) := by constructor <;> linarith [ht.2]
    simpa only [Function.comp_def, id_eq, show s + (t - s) = t by ring] using hp (t - s) hr
  · have hr : s - t ∈ Icc (0 : ℝ) s := by constructor <;> linarith [ht.1]
    simpa only [Function.comp_def, id_eq, sub_sub_cancel] using hm (s - t) hr

/-- Convergence of actual initial labels gives uniform convergence of the
constructed trajectories over the complete physical time interval. -/
theorem tendstoUniformlyOn_twoTimeFlow_labels {ι : Type*} {l : Filter ι}
    {x : ι → Plane} {y : Plane} (hx : Tendsto x l (𝓝 y))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TendstoUniformlyOn (fun i t ↦ twoTimeFlow F t s (x i))
      (fun t ↦ twoTimeFlow F t s y) l (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hlabel⟩ := twoTimeFlow_label_threshold hU hA hC hrange hF hspeed hmod hε
  filter_upwards [(Metric.tendsto_nhds.mp hx) η hη] with i hi t ht
  rw [dist_eq_norm, norm_sub_rev]
  exact hlabel hs (x i) y (by simpa only [dist_eq_norm] using hi.le) t ht

/-- Joint continuity of the actual maps in terminal time, anchor time and
label. Anchor dependence follows from the proved cocycle and bounded speed. -/
theorem continuous_twoTimeFlow :
    Continuous (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦ twoTimeFlow F p.1 p.2.1 p.2.2) := by
  have hbasic : 2 * U ≤ A := by linarith
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, hlabel⟩ := twoTimeFlow_label_threshold hU hA hC hrange hF hspeed hmod (half_pos hε)
  have hlabelcont : Continuous (fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦
      U * |p.2.1.1 - q.2.1.1| + ‖q.2.2 - p.2.2‖) := by fun_prop
  have hlabelzero : Tendsto (fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦
      U * |p.2.1.1 - q.2.1.1| + ‖q.2.2 - p.2.2‖) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self, abs_zero, norm_zero, mul_zero, zero_add] using hlabelcont.tendsto p
  have htimecont : Continuous (fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦ U * |q.1.1 - p.1.1|) := by fun_prop
  have htimezero : Tendsto (fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦ U * |q.1.1 - p.1.1|)
      (𝓝 p) (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using htimecont.tendsto p
  filter_upwards [hlabelzero.eventually (gt_mem_nhds hη), htimezero.eventually (gt_mem_nhds (half_pos hε))]
    with q hql hqt
  let y : Plane := twoTimeFlow F p.2.1 q.2.1 q.2.2
  have hy : ‖y - p.2.2‖ ≤ η := by
    have hdisp := twoTimeFlow_displacement hU hA hC hbasic hF hspeed hmod q.2.1.2 p.2.1.2 q.2.2
    have htri := norm_add_le (y - q.2.2) (q.2.2 - p.2.2)
    rw [sub_add_sub_cancel] at htri
    exact (htri.trans (add_le_add hdisp le_rfl)).trans hql.le
  have hspace := hlabel p.2.1.2 y p.2.2 hy q.1 q.1.2
  have hselected := anchoredTrajectory_spec hU hA hC hbasic hF hspeed hmod p.2.1.2 p.2.2
  have htime := (classical_trajectory_displacement hU hspeed hselected.1 hselected.2.2 p.1.2 q.1.2).trans_lt hqt
  change ‖twoTimeFlow F q.1 p.2.1 p.2.2 - twoTimeFlow F p.1 p.2.1 p.2.2‖ < ε / 2 at htime
  have hcoc := twoTimeFlow_cocycle hU hA hC hbasic hF hspeed hmod q.2.1.2 p.2.1.2 q.1.2 q.2.2
  rw [dist_eq_norm]
  change ‖twoTimeFlow F q.1 q.2.1 q.2.2 - twoTimeFlow F p.1 p.2.1 p.2.2‖ < ε
  rw [← hcoc]
  have htri := norm_add_le (twoTimeFlow F q.1 p.2.1 y - twoTimeFlow F q.1 p.2.1 p.2.2)
    (twoTimeFlow F q.1 p.2.1 p.2.2 - twoTimeFlow F p.1 p.2.1 p.2.2)
  rw [sub_add_sub_cancel] at htri
  exact htri.trans_lt (by linarith)

/-- The actual joint maps are measurable on the complete physical parameter
space, as a consequence of their proved continuity. -/
theorem measurable_twoTimeFlow :
    Measurable (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Plane ↦ twoTimeFlow F p.1 p.2.1 p.2.2) :=
  (continuous_twoTimeFlow hU hA hC hrange hF hspeed hmod).measurable

/-- Both the forward map from time zero and its actual inverse family are
jointly continuous in physical time and space. -/
theorem continuous_forward_inverse :
    Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ twoTimeFlow F p.1 0 p.2) ∧
      Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ twoTimeFlow F 0 p.1 p.2) := by
  let z : Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  have hj := continuous_twoTimeFlow hU hA hC hrange hF hspeed hmod
  exact ⟨hj.comp (show Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ (p.1, z, p.2)) by fun_prop),
    hj.comp (show Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ (z, p.1, p.2)) by fun_prop)⟩

end Flow

end EulerLean.Euler.Osgood
