import EulerLean.Euler.OsgoodPicard
import Mathlib.Analysis.ODE.Transform

/-!
# Actual two-time maps for prescribed bounded Osgood fields

Trajectories through arbitrary physical anchor times are constructed by actual
time reversal and the proved Picard theorem. Forward and backward uniqueness
then give the cocycle and inverse identities. This is prescribed-field ODE
analysis, not nonlinear Euler existence or measure preservation.
-/

noncomputable section

namespace EulerLean.Euler.Osgood

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Actual bounded velocity controls displacement of every classical curve
on the physical interval in both time directions. -/
theorem classical_trajectory_displacement {F : ℝ → Plane → Plane} {T U : ℝ}
    (hU : 0 ≤ U) (hspeed : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖F r x‖ ≤ U)
    {u : ℝ → Plane} (hu : ContDiff ℝ 1 u)
    (hode : ∀ r ∈ Icc (0 : ℝ) T, HasDerivAt u (F r (u r)) r)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u t - u s‖ ≤ U * |t - s| := by
  have hforward {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
      (hab : a ≤ b) : ‖u b - u a‖ ≤ U * (b - a) := by
    apply Flow.norm_sub_le_of_ac_ae_hasDerivAt hab hU hu.contDiffOn.absolutelyContinuousOnInterval
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩
    exact ⟨hode r hrT, hspeed r hrT _⟩
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hforward hs ht hst
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact hforward ht hs hts

/-- The actual ODE, actual bounded speed and actual Osgood modulus imply
uniqueness from the left endpoint. No integral inequality is assumed. -/
theorem classical_trajectories_unique_from_zero
    {F : ℝ → Plane → Plane} {T U A C : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U * T ≤ A)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    {a b : ℝ → Plane} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (haode : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt a (F t (a t)) t)
    (hbode : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt b (F t (b t)) t)
    (hinit : a 0 = b 0) : ∀ t ∈ Icc (0 : ℝ) T, a t = b t := by
  let f : ℝ → Plane := fun t ↦ a t - b t
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t‖ ≤ A := by
    have hda := classical_trajectory_displacement hU hspeed ha haode ⟨le_rfl, hT⟩ ht
    have hdb := classical_trajectory_displacement hU hspeed hb hbode ⟨le_rfl, hT⟩ ht
    have heq : f t = (a t - a 0) - (b t - b 0) := by dsimp [f]; rw [hinit]; abel
    rw [heq]
    apply (norm_sub_le _ _).trans
    rw [sub_zero, abs_of_nonneg ht.1] at hda hdb
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hU]
  have hv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt f (F t (a t) - F t (b t)) t ∧
        ‖F t (a t) - F t (b t)‖ ≤ C * osgoodModulus A ‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    exact ⟨(haode t htT).sub (hbode t htT), hmod t htT _ _ (hbound t htT)⟩
  have hzero := eq_zero_of_ac_ae_norm_deriv_le_osgood hT hA hC
    ((ha.sub hb).contDiffOn.absolutelyContinuousOnInterval)
    (show f 0 = 0 by exact sub_eq_zero.mpr hinit) hbound hv
  exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)

/-- Two actual classical trajectories that agree at any physical anchor
agree on the entire interval. Both signs in the time-reversed ODE are retained. -/
theorem classical_trajectories_unique_at_anchor
    {F : ℝ → Plane → Plane} {U A C s : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U ≤ A)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    (hs : s ∈ Icc (0 : ℝ) 1) {a b : ℝ → Plane}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (haode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (F t (a t)) t)
    (hbode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt b (F t (b t)) t)
    (hinit : a s = b s) : ∀ t ∈ Icc (0 : ℝ) 1, a t = b t := by
  have hplus (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - s)) : s + r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hs.1, hr.1, hr.2]
  have hminus (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) : s - r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hs.2, hr.1, hr.2]
  have hda (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - s)) :
      HasDerivAt (fun q ↦ a (s + q)) (F (s + r) (a (s + r))) r := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (haode (s + r) (hplus r hr)).scomp r ((hasDerivAt_id r).const_add s)
  have hdb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - s)) :
      HasDerivAt (fun q ↦ b (s + q)) (F (s + r) (b (s + r))) r := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hbode (s + r) (hplus r hr)).scomp r ((hasDerivAt_id r).const_add s)
  have hforward := classical_trajectories_unique_from_zero
    (F := fun r x ↦ F (s + r) x) (by linarith [hs.2] : 0 ≤ 1 - s) hU hA hC
    (by nlinarith [mul_le_mul_of_nonneg_left hs.1 hU] : 2 * U * (1 - s) ≤ A)
    (fun r hr x ↦ hspeed _ (hplus r hr) x) (fun r hr x y hxy ↦ hmod _ (hplus r hr) x y hxy)
    (ha.comp (contDiff_const.add contDiff_id)) (hb.comp (contDiff_const.add contDiff_id)) hda hdb
    (by simpa only [Function.comp_def, id_eq, add_zero] using hinit)
  have hda' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) :
      HasDerivAt (fun q ↦ a (s - q)) (-F (s - r) (a (s - r))) r := by
    simpa only [Function.comp_def, id_eq, neg_one_smul] using
      (haode (s - r) (hminus r hr)).scomp r ((hasDerivAt_id r).const_sub s)
  have hdb' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) :
      HasDerivAt (fun q ↦ b (s - q)) (-F (s - r) (b (s - r))) r := by
    simpa only [Function.comp_def, id_eq, neg_one_smul] using
      (hbode (s - r) (hminus r hr)).scomp r ((hasDerivAt_id r).const_sub s)
  have hbackward := classical_trajectories_unique_from_zero
    (F := fun r x ↦ -F (s - r) x) hs.1 hU hA hC
    (by nlinarith [mul_le_mul_of_nonneg_left hs.2 hU] : 2 * U * s ≤ A)
    (fun r hr x ↦ by simpa only [norm_neg] using hspeed _ (hminus r hr) x)
    (fun r hr x y hxy ↦ by rw [neg_sub_neg, norm_sub_rev]; exact hmod _ (hminus r hr) x y hxy)
    (ha.comp (contDiff_const.sub contDiff_id)) (hb.comp (contDiff_const.sub contDiff_id)) hda' hdb'
    (by simpa only [Function.comp_def, id_eq, sub_zero] using hinit)
  intro t ht
  rcases le_total s t with hst | hts
  · have hr : t - s ∈ Icc (0 : ℝ) (1 - s) := by constructor <;> linarith [ht.2]
    simpa only [Function.comp_def, id_eq, show s + (t - s) = t by ring] using hforward (t - s) hr
  · have hr : s - t ∈ Icc (0 : ℝ) s := by constructor <;> linarith [ht.1]
    simpa only [Function.comp_def, id_eq, sub_sub_cancel] using hbackward (s - t) hr

/-- A trajectory through an arbitrary anchor is constructed by solving the
actual reversed field first, then the original field from its time-zero value.
Actual uniqueness identifies the two curves on their common time interval. -/
theorem exists_trajectory_at_anchor {F : ℝ → Plane → Plane} {U A C s : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U ≤ A)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)
    (hs : s ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ∃ u : ℝ → Plane, ContDiff ℝ 1 u ∧ u s = x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (F t (u t)) t := by
  let G : ℝ → Plane → Plane := fun r y ↦ -F (s - r) y
  have htime (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) : s - r ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hr.1, hr.2, hs.2]
  have hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) s ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × Plane ↦ (s - p.1, p.2)) := by fun_prop
    exact (hF.comp hmap.continuousOn (fun p hp ↦ ⟨htime p.1 hp.1, mem_univ _⟩)).neg
  have hGs (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) (y : Plane) : ‖G r y‖ ≤ U := by
    simpa only [G, norm_neg] using hspeed _ (htime r hr) y
  have hGm (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) (y z : Plane) (hyz : ‖y - z‖ ≤ A) :
      ‖G r y - G r z‖ ≤ C * osgoodModulus A ‖y - z‖ := by
    change ‖-F (s - r) y - -F (s - r) z‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev]
    exact hmod _ (htime r hr) y z hyz
  have hranges : 2 * U * s ≤ A := by nlinarith [mul_le_mul_of_nonneg_left hs.2 hU]
  obtain ⟨b, hb, hb0, _, hbeq⟩ := exists_trajectory_of_bounded_osgood_on_interval
    (F := G) hs.1 hU hA hC hG hGs hranges hGm x
  obtain ⟨u, hu, hu0, _, hueq⟩ := exists_trajectory_of_bounded_osgood_on_interval
    (F := F) (by norm_num : (0 : ℝ) ≤ 1) hU hA hC hF hspeed
    (by simpa only [mul_one] using hrange) hmod (b s)
  let β : ℝ → Plane := fun t ↦ b (s - t)
  have hβ : ContDiff ℝ 1 β := hb.comp (contDiff_const.sub contDiff_id)
  have hβode (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : HasDerivAt β (F t (β t)) t := by
    have hr : s - t ∈ Icc (0 : ℝ) s := by constructor <;> linarith [ht.1, ht.2]
    simpa only [β, G, Function.comp_def, id_eq, neg_one_smul, neg_neg, sub_sub_cancel] using
      ((hbeq (s - t) hr).2.2.1).scomp t ((hasDerivAt_id t).const_sub s)
  have hsame := classical_trajectories_unique_from_zero hs.1 hU hA hC hranges
    (fun t ht y ↦ hspeed t ⟨ht.1, ht.2.trans hs.2⟩ y)
    (fun t ht y z hyz ↦ hmod t ⟨ht.1, ht.2.trans hs.2⟩ y z hyz) hu hβ
    (fun t ht ↦ (hueq t ⟨ht.1, ht.2.trans hs.2⟩).2.2.1) hβode
    (by simpa only [β, sub_zero] using hu0)
  refine ⟨u, hu, ?_, fun t ht ↦ (hueq t ht).2.2.1⟩
  calc
    u s = β s := hsame s ⟨hs.1, le_rfl⟩
    _ = x := by simpa only [β, sub_self] using hb0

/-- The predicate records the actual curve, its anchor and its actual ODE.
It is proved inhabited below from field hypotheses before selection is used. -/
def IsAnchoredTrajectory (F : ℝ → Plane → Plane) (s : ℝ) (x : Plane) (u : ℝ → Plane) : Prop :=
  ContDiff ℝ 1 u ∧ u s = x ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (F t (u t)) t

/-- Select one actual entire-interval curve wherever existence has been
proved. Values outside this domain have no asserted trajectory property. -/
def anchoredTrajectory (F : ℝ → Plane → Plane) (s : ℝ) (x : Plane) : ℝ → Plane := by
  classical
  exact if h : ∃ u, IsAnchoredTrajectory F s x u then Classical.choose h else fun _ ↦ x

/-- The genuine two-time map: terminal time, anchor time, initial point. -/
def twoTimeFlow (F : ℝ → Plane → Plane) (t s : ℝ) (x : Plane) : Plane :=
  anchoredTrajectory F s x t

section Flow

variable {F : ℝ → Plane → Plane} {U A C : ℝ}
  (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U ≤ A)
  (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ))
  (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
  (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
    ‖F t x - F t y‖ ≤ C * osgoodModulus A ‖x - y‖)

include hU hA hC hrange hF hspeed hmod

theorem anchoredTrajectory_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : Plane) :
    IsAnchoredTrajectory F s x (anchoredTrajectory F s x) := by
  classical
  have hex : ∃ u, IsAnchoredTrajectory F s x u :=
    exists_trajectory_at_anchor hU hA hC hrange hF hspeed hmod hs x
  rw [anchoredTrajectory, dif_pos hex]
  exact Classical.choose_spec hex

theorem twoTimeFlow_contDiff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ContDiff ℝ 1 (fun t ↦ twoTimeFlow F t s x) :=
  (anchoredTrajectory_spec hU hA hC hrange hF hspeed hmod hs x).1

theorem twoTimeFlow_diag {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : Plane) :
    twoTimeFlow F s s x = x :=
  (anchoredTrajectory_spec hU hA hC hrange hF hspeed hmod hs x).2.1

theorem twoTimeFlow_hasDerivAt {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    HasDerivAt (fun r ↦ twoTimeFlow F r s x) (F t (twoTimeFlow F t s x)) t :=
  (anchoredTrajectory_spec hU hA hC hrange hF hspeed hmod hs x).2.2 t ht

/-- The chosen trajectory agrees with every genuine classical curve through
the same anchor; the choice cannot change any physical-time value. -/
theorem anchoredTrajectory_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : Plane}
    {u : ℝ → Plane} (hu : ContDiff ℝ 1 u) (hus : u s = x)
    (huode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (F t (u t)) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, twoTimeFlow F t s x = u t := by
  have hselected := anchoredTrajectory_spec hU hA hC hrange hF hspeed hmod hs x
  exact classical_trajectories_unique_at_anchor hU hA hC hrange hspeed hmod hs
    hselected.1 hu hselected.2.2 huode (hselected.2.1.trans hus.symm)

/-- The genuine nonautonomous cocycle identity, with all three physical times
independent. No autonomous time-translation identity is imposed. -/
theorem twoTimeFlow_cocycle {s r t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    twoTimeFlow F t r (twoTimeFlow F r s x) = twoTimeFlow F t s x := by
  exact anchoredTrajectory_eq hU hA hC hrange hF hspeed hmod hr
    (twoTimeFlow_contDiff hU hA hC hrange hF hspeed hmod hs x) rfl
    (fun q hq ↦ twoTimeFlow_hasDerivAt hU hA hC hrange hF hspeed hmod hs hq x) t ht

/-- Reversing the two physical times gives genuine pointwise left and right
inverses on the whole plane. Measure preservation remains a separate obligation. -/
theorem twoTimeFlow_inverse {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    twoTimeFlow F s t (twoTimeFlow F t s x) = x ∧
      twoTimeFlow F t s (twoTimeFlow F s t x) = x := by
  constructor
  · exact (twoTimeFlow_cocycle hU hA hC hrange hF hspeed hmod hs ht hs x).trans
      (twoTimeFlow_diag hU hA hC hrange hF hspeed hmod hs x)
  · exact (twoTimeFlow_cocycle hU hA hC hrange hF hspeed hmod ht hs ht x).trans
      (twoTimeFlow_diag hU hA hC hrange hF hspeed hmod ht x)

theorem twoTimeFlow_bijective {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : Function.Bijective (twoTimeFlow F t s) := by
  have hleft : Function.LeftInverse (twoTimeFlow F s t) (twoTimeFlow F t s) :=
    fun x ↦ (twoTimeFlow_inverse hU hA hC hrange hF hspeed hmod hs ht x).1
  have hright : Function.RightInverse (twoTimeFlow F s t) (twoTimeFlow F t s) :=
    fun x ↦ (twoTimeFlow_inverse hU hA hC hrange hF hspeed hmod hs ht x).2
  exact ⟨hleft.injective, hright.surjective⟩

theorem twoTimeFlow_displacement {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ‖twoTimeFlow F t s x - x‖ ≤ U * |t - s| := by
  have hselected := anchoredTrajectory_spec hU hA hC hrange hF hspeed hmod hs x
  have hbound := classical_trajectory_displacement hU hspeed hselected.1 hselected.2.2 hs ht
  change ‖anchoredTrajectory F s x t - x‖ ≤ _
  simpa only [hselected.2.1] using hbound

/-- Absolute integrability and FTC give the actual two-time integral equation,
including backward terminal times. -/
theorem twoTimeFlow_integral_equation {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    IntervalIntegrable (fun r ↦ F r (twoTimeFlow F r s x)) volume s t ∧
      twoTimeFlow F t s x = x + ∫ r in s..t, F r (twoTimeFlow F r s x) := by
  have hvelocity : ContinuousOn (fun r ↦ F r (twoTimeFlow F r s x)) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_id.prodMk
      (twoTimeFlow_contDiff hU hA hC hrange hF hspeed hmod hs x).continuous).continuousOn
      (fun r hr ↦ ⟨hr, mem_univ _⟩)
  have hint : IntervalIntegrable (fun r ↦ F r (twoTimeFlow F r s x)) volume s t :=
    (hvelocity.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  refine ⟨hint, ?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ twoTimeFlow_hasDerivAt hU hA hC hrange hF hspeed hmod hs
      (uIcc_subset_Icc hs ht hr) x) hint
  rw [hFTC, twoTimeFlow_diag hU hA hC hrange hF hspeed hmod hs x]
  abel

end Flow

end EulerLean.Euler.Osgood
