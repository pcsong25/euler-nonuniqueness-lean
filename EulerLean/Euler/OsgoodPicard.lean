import EulerLean.Euler.OsgoodCauchy
import EulerLean.Euler.OsgoodUniqueness
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual Picard iterates for bounded Osgood fields

This is a trajectory construction for a prescribed field, an analytical input
for the bounded-vorticity argument near Lemma 6.2 (PDF pp.63–64). The iterates
below are actual Bochner integrals. Their range, recurrence and convergence
are proved; no Lipschitz assumption, flow existence, or Euler existence is used.
-/

noncomputable section

namespace EulerLean.Euler.Osgood

open MeasureTheory Measure Set Filter
open scoped Topology ENNReal

/-- The actual integral Picard iterates starting from one constant curve. -/
def picardIterate (F : ℝ → Plane → Plane) (x₀ : Plane) : ℕ → ℝ → Plane
  | 0 => fun _ ↦ x₀
  | n + 1 => fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, F s (picardIterate F x₀ n s)

@[simp] theorem picardIterate_zero (F : ℝ → Plane → Plane) (x₀ : Plane) (t : ℝ) :
    picardIterate F x₀ 0 t = x₀ := rfl

@[simp] theorem picardIterate_succ (F : ℝ → Plane → Plane) (x₀ : Plane) (n : ℕ) (t : ℝ) :
    picardIterate F x₀ (n + 1) t = x₀ + ∫ s in (0 : ℝ)..t, F s (picardIterate F x₀ n s) := rfl

/-- All actual Picard curves are continuous, without any spatial Lipschitz hypothesis. -/
theorem continuous_picardIterate {F : ℝ → Plane → Plane}
    (hF : Continuous (Function.uncurry F)) (x₀ : Plane) (n : ℕ) :
    Continuous (picardIterate F x₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n hn =>
    have hg : Continuous (fun s ↦ F s (picardIterate F x₀ n s)) :=
      hF.comp (continuous_id.prodMk hn)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add x₀).continuousAt

/-- Genuine absolute integrability of every tested Picard integrand. -/
theorem intervalIntegrable_picardIntegrand {F : ℝ → Plane → Plane}
    (hF : Continuous (Function.uncurry F)) (x₀ : Plane) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ F s (picardIterate F x₀ n s)) volume a b :=
  (hF.comp (continuous_id.prodMk (continuous_picardIterate hF x₀ n))).intervalIntegrable a b

/-- Ordinary derivatives of the actual primitive iterates, including the initial time. -/
theorem hasDerivAt_picardIterate_succ {F : ℝ → Plane → Plane}
    (hF : Continuous (Function.uncurry F)) (x₀ : Plane) (n : ℕ) (t : ℝ) :
    HasDerivAt (picardIterate F x₀ (n + 1)) (F t (picardIterate F x₀ n t)) t := by
  have hg := hF.comp (continuous_id.prodMk (continuous_picardIterate hF x₀ n))
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add x₀

/-- Uniform bounded speed gives the actual range of every iterate. -/
theorem norm_picardIterate_sub_initial_le {F : ℝ → Plane → Plane} {T U : ℝ}
    (hU : 0 ≤ U) (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U)
    (x₀ : Plane) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖picardIterate F x₀ n t - x₀‖ ≤ U * t := by
  cases n with
  | zero => simpa only [picardIterate_zero, sub_self, norm_zero] using mul_nonneg hU ht.1
  | succ n =>
    rw [picardIterate_succ, add_sub_cancel_left]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ F s (picardIterate F x₀ n s)) (a := 0) (b := t) (C := U) (fun s hs ↦ ?_)
    · simpa only [sub_zero, abs_of_nonneg ht.1] using hbound
    · rw [uIoc_of_le ht.1] at hs
      exact hspeed s ⟨hs.1.le, hs.2.trans ht.2⟩ _

/-- Any two actual iterates have one common finite separation bound. -/
theorem norm_picardIterate_sub_le {F : ℝ → Plane → Plane} {T U : ℝ}
    (hU : 0 ≤ U) (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U)
    (x₀ : Plane) (n m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖picardIterate F x₀ n t - picardIterate F x₀ m t‖ ≤ 2 * U * T := by
  have hn := norm_picardIterate_sub_initial_le hU hspeed x₀ n ht
  have hm := norm_picardIterate_sub_initial_le hU hspeed x₀ m ht
  have htri := norm_sub_le (picardIterate F x₀ n t - x₀) (picardIterate F x₀ m t - x₀)
  rw [sub_sub_sub_cancel_right] at htri
  nlinarith [mul_le_mul_of_nonneg_left ht.2 hU]

/-- The actual running supremum of the distance of two Picard curves. -/
def picardDistance (F : ℝ → Plane → Plane) (x₀ : Plane) (n m : ℕ) : ℝ → ℝ :=
  runningNorm (fun t ↦ picardIterate F x₀ n t - picardIterate F x₀ m t)

/-- The double-iterate recurrence is derived from actual Bochner integrals and
the field's actual Osgood modulus; it is not a construction hypothesis. -/
theorem picardDistance_recurrence {F : ℝ → Plane → Plane} {T U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hF : Continuous (Function.uncurry F))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U) (hrange : 2 * U * T ≤ A)
    (hmod : ∀ s ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F s x - F s y‖ ≤ C * osgoodModulus A ‖x - y‖)
    (x₀ : Plane) (n m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    picardDistance F x₀ (n + 1) (m + 1) t ≤
      C * ∫ s in (0 : ℝ)..t, osgoodModulus A (picardDistance F x₀ n m s) := by
  let D := picardDistance F x₀ n m
  obtain ⟨hDmono, hDbound, hnorm⟩ := runningNorm_properties
    (fun s hs ↦ (norm_picardIterate_sub_le hU hspeed x₀ n m hs).trans hrange)
  have hφD : MonotoneOn (fun s ↦ osgoodModulus A (D s)) (Icc 0 T) :=
    fun s hs a ha hsa ↦ monotoneOn_osgoodModulus hA (hDbound s hs) (hDbound a ha) (hDmono hs ha hsa)
  have hint {a : ℝ} (ha : a ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable (fun s ↦ osgoodModulus A (D s)) volume 0 a := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le ha.1]
    exact hφD.mono (Icc_subset_Icc le_rfl ha.2)
  have hpoint (a : ℝ) (ha : a ∈ Icc (0 : ℝ) T) :
      ‖picardIterate F x₀ (n + 1) a - picardIterate F x₀ (m + 1) a‖ ≤
        C * ∫ s in (0 : ℝ)..a, osgoodModulus A (D s) := by
    rw [picardIterate_succ, picardIterate_succ, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_picardIntegrand hF x₀ n 0 a)
        (intervalIntegrable_picardIntegrand hF x₀ m 0 a), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le ha.1 _ ((hint ha).const_mul C)
    filter_upwards [] with s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ha.2⟩
    apply (hmod s hsT _ _ ((norm_picardIterate_sub_le hU hspeed x₀ n m hsT).trans hrange)).trans
    exact mul_le_mul_of_nonneg_left (monotoneOn_osgoodModulus hA
      ⟨norm_nonneg _, (norm_picardIterate_sub_le hU hspeed x₀ n m hsT).trans hrange⟩
      (hDbound s hsT) (hnorm s hsT)) hC
  apply csSup_le (show ((fun s ↦ ‖picardIterate F x₀ (n + 1) s -
    picardIterate F x₀ (m + 1) s‖) '' Icc 0 t).Nonempty from
      ⟨_, 0, ⟨le_rfl, ht.1⟩, rfl⟩)
  rintro z ⟨a, ha, rfl⟩
  apply (hpoint a ⟨ha.1, ha.2.trans ht.2⟩).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply intervalIntegral.integral_mono_interval le_rfl ha.1 ha.2 _ (hint ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact osgoodModulus_nonneg (hDbound s ⟨hs.1.le, hs.2.trans ht.2⟩).1
    (hDbound s ⟨hs.1.le, hs.2.trans ht.2⟩).2

/-- Uniform Cauchy convergence is derived for the actual Picard iterates from
their proved double recurrence and their common bounded range. -/
theorem picardIterates_uniformlyCauchy {F : ℝ → Plane → Plane} {T U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hF : Continuous (Function.uncurry F))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U) (hrange : 2 * U * T ≤ A)
    (hmod : ∀ s ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F s x - F s y‖ ≤ C * osgoodModulus A ‖x - y‖) (x₀ : Plane) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖picardIterate F x₀ n t - picardIterate F x₀ m t‖ ≤ ε := by
  have hprops (n m : ℕ) := runningNorm_properties
    (fun t ht ↦ (norm_picardIterate_sub_le hU hspeed x₀ n m ht).trans hrange)
  have hconv := forall_le_of_le_integral_osgoodModulus (picardDistance F x₀) hA hC
    (fun n m ↦ (hprops n m).1) (fun n m t ht ↦ ((hprops n m).2.1 t ht).1)
    (fun n m t ht ↦ ((hprops n m).2.1 t ht).2)
    (fun n m t ht ↦ picardDistance_recurrence hU hA hC hF hspeed hrange hmod x₀ n m ht)
  intro ε hε
  obtain ⟨N, hN⟩ := hconv ε hε
  exact ⟨N, fun n hn m hm t ht ↦ ((hprops n m).2.2 t ht).trans (hN n hn m hm t ht)⟩

/-- The actual iterates converge to an actual continuous curve uniformly on
the whole finite interval. No convergence condition is left as a hypothesis. -/
theorem exists_picard_uniform_limit {F : ℝ → Plane → Plane} {T U A C : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hF : Continuous (Function.uncurry F))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U) (hrange : 2 * U * T ≤ A)
    (hmod : ∀ s ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F s x - F s y‖ ≤ C * osgoodModulus A ‖x - y‖) (x₀ : Plane) :
    ∃ p : ℝ → Plane, Continuous p ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
        ‖picardIterate F x₀ n t - p t‖ < ε) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ‖p t - x₀‖ ≤ U * t := by
  let P (n : ℕ) : C(Icc (0 : ℝ) T, Plane) :=
    ⟨fun t ↦ picardIterate F x₀ n t.1, (continuous_picardIterate hF x₀ n).comp continuous_subtype_val⟩
  have hPcauchy : CauchySeq P := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := picardIterates_uniformlyCauchy hU hA hC hF hspeed hrange hmod x₀
      (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn m hm ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    apply (ContinuousMap.dist_le (half_pos hε).le).mpr
    intro t
    simpa only [P, ContinuousMap.coe_mk, dist_eq_norm] using hN n hn m hm t.1 t.2
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hPcauchy
  let p' := IccExtend hT p
  have hpcont : Continuous p' := p.continuous.Icc_extend' (h := hT)
  have hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      ‖picardIterate F x₀ n t - p' t‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp) ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t ht
    have h := (ContinuousMap.dist_apply_le_dist (f := P n) (g := p) ⟨t, ht⟩).trans_lt (hN n hn)
    simpa only [P, ContinuousMap.coe_mk, p', IccExtend_of_mem hT p ht, dist_eq_norm] using h
  refine ⟨p', hpcont, hunif, ?_⟩
  intro t ht
  have hpt : Tendsto (fun n ↦ picardIterate F x₀ n t) atTop (𝓝 (p' t)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := (eventually_atTop.mp (hunif ε hε))
    exact ⟨N, fun n hn ↦ by simpa only [dist_eq_norm] using hN n hn t ht⟩
  exact le_of_tendsto ((hpt.sub_const x₀).norm) (Eventually.of_forall
    fun n ↦ norm_picardIterate_sub_initial_le hU hspeed x₀ n ht)

/-- Dominated convergence passes from the actual Picard primitives to the
actual integral equation of their uniform limit. The uniform bound is on the
given field itself and supplies an integrable dominator. -/
theorem picard_uniform_limit_integral_equation {F : ℝ → Plane → Plane}
    {T U : ℝ} (hF : Continuous (Function.uncurry F))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U)
    (x₀ : Plane) {p : ℝ → Plane}
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      ‖picardIterate F x₀ n t - p t‖ < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, p t = x₀ + ∫ s in (0 : ℝ)..t, F s (p s) := by
  have hpt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      Tendsto (fun n ↦ picardIterate F x₀ n s) atTop (𝓝 (p s)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hunif ε hε).mono fun n hn ↦ by simpa only [dist_eq_norm] using hn s hs
  intro t ht
  have hintlim : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, F s (picardIterate F x₀ n s))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, F s (p s))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ)) (fun _ ↦ U)
    · exact Eventually.of_forall fun n ↦ (intervalIntegrable_picardIntegrand hF x₀ n 0 t).def'.aestronglyMeasurable
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact hspeed s ⟨hs.1.le, hs.2.trans ht.2⟩ _
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact hF.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := s)).prodMk_nhds (hpt s ⟨hs.1.le, hs.2.trans ht.2⟩))
  have hleft := (hpt t ht).comp (tendsto_add_atTop_nat 1)
  have hright : Tendsto (fun n : ℕ ↦ picardIterate F x₀ (n + 1) t) atTop
      (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, F s (p s))) := hintlim.const_add x₀
  exact tendsto_nhds_unique hleft hright

/-- Actual existence on the whole finite interval for a jointly continuous,
globally bounded prescribed Osgood field. The final hypotheses concern only
the field; Picard recurrence, convergence, integrability, the integral equation
and ordinary ODE are all derived. The same constructed trajectory is `C¹`,
absolutely continuous, and the uniform limit of the actual iterates. -/
theorem exists_trajectory_of_bounded_osgood {F : ℝ → Plane → Plane} {T U A C : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hF : Continuous (Function.uncurry F))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U) (hrange : 2 * U * T ≤ A)
    (hmod : ∀ s ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F s x - F s y‖ ≤ C * osgoodModulus A ‖x - y‖) (x₀ : Plane) :
    ∃ u : ℝ → Plane, ContDiff ℝ 1 u ∧ u 0 = x₀ ∧ AbsolutelyContinuousOnInterval u 0 T ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
        ‖picardIterate F x₀ n t - u t‖ < ε) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun s ↦ F s (u s)) volume 0 t ∧
        u t = x₀ + ∫ s in (0 : ℝ)..t, F s (u s) ∧
        HasDerivAt u (F t (u t)) t ∧ ‖u t - x₀‖ ≤ U * t := by
  obtain ⟨p, hpcont, hunif, hprange⟩ := exists_picard_uniform_limit hT hU hA hC hF hspeed hrange hmod x₀
  have hpeq := picard_uniform_limit_integral_equation hF hspeed x₀ hunif
  let u : ℝ → Plane := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, F s (p s)
  have hg : Continuous (fun s ↦ F s (p s)) := hF.comp (continuous_id.prodMk hpcont)
  have hdu (t : ℝ) : HasDerivAt u (F t (p t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add x₀
  have huc1 : ContDiff ℝ 1 u := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t ↦ (hdu t).differentiableAt, ?_⟩
    rw [show deriv u = (fun t ↦ F t (p t)) from funext fun t ↦ (hdu t).deriv]
    exact hg
  have hup (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : u t = p t := (hpeq t ht).symm
  refine ⟨u, huc1, by simp [u], huc1.contDiffOn.absolutelyContinuousOnInterval, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hunif ε hε] with n hn
    intro t ht
    rw [hup t ht]
    exact hn t ht
  · intro t ht
    refine ⟨(hF.comp (continuous_id.prodMk huc1.continuous)).intervalIntegrable 0 t, ?_, ?_, ?_⟩
    · change x₀ + ∫ s in (0 : ℝ)..t, F s (p s) = _
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      change F s (p s) = F s (u s)
      rw [hup s ⟨hs.1, hs.2.trans ht.2⟩]
    · rw [hup t ht]
      exact hdu t
    · rw [hup t ht]
      exact hprange t ht

/-- The field only needs joint continuity on the physical time slab. Projection
of the time variable constructs a continuous extension for the Picard proof;
the resulting same trajectory solves the original field at every physical time. -/
theorem exists_trajectory_of_bounded_osgood_on_interval
    {F : ℝ → Plane → Plane} {T U A C : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) T ×ˢ univ))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖F s x‖ ≤ U) (hrange : 2 * U * T ≤ A)
    (hmod : ∀ s ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖F s x - F s y‖ ≤ C * osgoodModulus A ‖x - y‖) (x₀ : Plane) :
    ∃ u : ℝ → Plane, ContDiff ℝ 1 u ∧ u 0 = x₀ ∧ AbsolutelyContinuousOnInterval u 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun s ↦ F s (u s)) volume 0 t ∧
        u t = x₀ + ∫ s in (0 : ℝ)..t, F s (u s) ∧
        HasDerivAt u (F t (u t)) t ∧ ‖u t - x₀‖ ≤ U * t := by
  let G : ℝ → Plane → Plane := fun s x ↦ F (projIcc 0 T hT s) x
  have hG : Continuous (Function.uncurry G) :=
    hF.comp_continuous
      (((continuous_subtype_val.comp (continuous_projIcc (h := hT))).comp continuous_fst).prodMk continuous_snd)
      (fun p ↦ ⟨(projIcc 0 T hT p.1).2, mem_univ p.2⟩)
  have hGspeed (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (x : Plane) : ‖G s x‖ ≤ U := by
    simpa only [G, projIcc_of_mem hT hs] using hspeed s hs x
  have hGmod (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
      ‖G s x - G s y‖ ≤ C * osgoodModulus A ‖x - y‖ := by
    simpa only [G, projIcc_of_mem hT hs] using hmod s hs x y hxy
  obtain ⟨u, hu1, hu0, huac, _, hueq⟩ :=
    exists_trajectory_of_bounded_osgood hT hU hA hC hG hGspeed hrange hGmod x₀
  have hFu : ContinuousOn (fun s ↦ F s (u s)) (Icc (0 : ℝ) T) :=
    hF.comp (continuous_id.prodMk hu1.continuous).continuousOn (fun s hs ↦ ⟨hs, mem_univ _⟩)
  refine ⟨u, hu1, hu0, huac, ?_⟩
  intro t ht
  have hint : IntervalIntegrable (fun s ↦ F s (u s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hFu.mono (Icc_subset_Icc le_rfl ht.2)
  refine ⟨hint, ?_, ?_, (hueq t ht).2.2.2⟩
  · apply (hueq t ht).2.1.trans
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    change G s (u s) = F s (u s)
    simp only [G, projIcc_of_mem hT hsT]
  · simpa only [G, projIcc_of_mem hT ht] using (hueq t ht).2.2.1

end EulerLean.Euler.Osgood
