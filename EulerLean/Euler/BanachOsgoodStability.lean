import EulerLean.Euler.OsgoodStability

/-!
# Genuine perturbed Osgood estimates for complete Banach curves

The envelope is constructed from the actual norm of a curve. An ordinary
Banach derivative and its actual time integrability give FTC, before any
scalar integral comparison is used. This permits the regularized compact-label
configuration curves to use the same proved scalar Osgood comparison without
assuming a configuration recurrence or convergence.
-/

noncomputable section

namespace EulerLean.Euler.Osgood.Banach

open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

def runningNorm (f : ℝ → E) (t : ℝ) : ℝ :=
  sSup ((fun s => ‖f s‖) '' Icc 0 t)

theorem runningNorm_properties {f : ℝ → E} {T A : ℝ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ A) :
    MonotoneOn (runningNorm f) (Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ runningNorm f t ∧ runningNorm f t ≤ A) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ runningNorm f t := by
  have hne (t : ℝ) (ht : 0 ≤ t) : ((fun s ↦ ‖f s‖) '' Icc 0 t).Nonempty :=
    ⟨‖f 0‖, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd (t : ℝ) (ht : t ≤ T) : BddAbove ((fun s ↦ ‖f s‖) '' Icc 0 t) := by
    refine ⟨A, ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact hbound s ⟨hs.1, hs.2.trans ht⟩
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t‖ ≤ runningNorm f t :=
    le_csSup (hbdd t ht.2) (mem_image_of_mem _ ⟨ht.1, le_rfl⟩)
  refine ⟨?_, ?_, hnorm⟩
  · intro s hs t ht hst
    apply csSup_le (hne s hs.1)
    rintro z ⟨a, ha, rfl⟩
    exact le_csSup (hbdd t ht.2) (mem_image_of_mem _ ⟨ha.1, ha.2.trans hst⟩)
  · intro t ht
    refine ⟨(norm_nonneg _).trans (hnorm t ht), csSup_le (hne t ht.1) ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact hbound s ⟨hs.1, hs.2.trans ht.2⟩


/-- The actual derivative bound implies the actual running-norm integral
inequality; the latter is a conclusion, not an assumed recurrence. -/
theorem runningNorm_integral_of_derivative [NormedSpace ℝ E] [CompleteSpace E]
    {f v : ℝ → E} {T A C δ : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hA : 0 < A) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hf0 : f 0 = 0) (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt f (v t) t)
    (hvint : IntervalIntegrable v volume 0 T)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ A)
    (hvbound : ∀ t ∈ Icc (0 : ℝ) T,
      ‖v t‖ ≤ δ + C * osgoodModulus A ‖f t‖) :
    MonotoneOn (runningNorm f) (Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ runningNorm f t ∧ runningNorm f t ≤ A) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        runningNorm f t ≤ δ + C * ∫ s in 0..t, osgoodModulus A (runningNorm f s) := by
  obtain ⟨hw, hwb, hnorm⟩ := runningNorm_properties hbound
  have hphi : MonotoneOn (fun s => osgoodModulus A (runningNorm f s)) (Icc 0 T) :=
    fun s hs t ht hst => monotoneOn_osgoodModulus hA (hwb s hs) (hwb t ht) (hw hs ht hst)
  have hint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable (fun s => osgoodModulus A (runningNorm f s)) volume 0 t := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hphi.mono (Icc_subset_Icc le_rfl ht.2)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 ≤ osgoodModulus A (runningNorm f t) := osgoodModulus_nonneg (hwb t ht).1 (hwb t ht).2
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖f t‖ ≤ δ + C * ∫ s in 0..t, osgoodModulus A (runningNorm f s) := by
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    have hvsmall := hvint.mono_set hsub
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by
        rw [uIcc_of_le ht.1] at hs
        exact ⟨hs.1, hs.2.trans ht.2⟩)) hvsmall
    rw [hf0, sub_zero] at heq
    have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
        ‖v s‖ ≤ δ + C * osgoodModulus A (runningNorm f s) := by
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      exact (hvbound s hsT).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (monotoneOn_osgoodModulus hA
          ⟨norm_nonneg _, hbound s hsT⟩ (hwb s hsT) (hnorm s hsT)) hC))
    calc
      ‖f t‖ = ‖∫ s in 0..t, v s‖ := congrArg norm heq.symm
      _ ≤ ∫ s in 0..t, ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in 0..t, δ + C * osgoodModulus A (runningNorm f s) :=
        intervalIntegral.integral_mono_on ht.1 hvsmall.norm
          (intervalIntegrable_const.add ((hint ht).const_mul C)) hb
      _ = δ * t + C * ∫ s in 0..t, osgoodModulus A (runningNorm f s) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const ((hint ht).const_mul C),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp only [sub_zero, smul_eq_mul, mul_comm]
      _ ≤ _ := add_le_add (mul_le_of_le_one_right hδ (ht.2.trans hT1)) le_rfl
  refine ⟨hw, hwb, ?_⟩
  intro t ht
  apply csSup_le (show ((fun s => ‖f s‖) '' Icc 0 t).Nonempty from
    ⟨‖f 0‖, 0, ⟨le_rfl, ht.1⟩, rfl⟩)
  rintro z ⟨s, hs, rfl⟩
  apply (hpoint s ⟨hs.1, hs.2.trans ht.2⟩).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hC
  apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 _ (hint ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hpos r ⟨hr.1.le, hr.2.trans ht.2⟩

/-- One scalar threshold works for actual curves in any fixed complete
Banach state space, before the curves, derivatives and physical interval. -/
theorem exists_curve_threshold [NormedSpace ℝ E] [CompleteSpace E]
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {f v : ℝ → E} {T δ : ℝ}, 0 ≤ T → T ≤ 1 → 0 ≤ δ →
      f 0 = 0 → (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt f (v t) t) →
      IntervalIntegrable v volume 0 T →
      (∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ A) →
      (∀ t ∈ Icc (0 : ℝ) T, ‖v t‖ ≤ δ + C * osgoodModulus A ‖f t‖) →
      δ ≤ η → ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ < ε := by
  obtain ⟨η, hη, hthreshold⟩ := exists_perturbed_osgood_threshold (T₀ := 1) hA hC hε
  refine ⟨η, hη, ?_⟩
  intro f v T δ hT hT1 hδ hf0 hderiv hvint hbound hvbound hsmall
  obtain ⟨hw, hwb, hineq⟩ := runningNorm_integral_of_derivative
    hT hT1 hA hC hδ hf0 hderiv hvint hbound hvbound
  have hnorm := (runningNorm_properties hbound).2.2
  have h := hthreshold hT hT1 hw (fun t ht => (hwb t ht).1)
    (fun t ht => (hwb t ht).2) hineq hsmall
  exact fun t ht => (hnorm t ht).trans_lt (h t ht)

end EulerLean.Euler.Osgood.Banach
