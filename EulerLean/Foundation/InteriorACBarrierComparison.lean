import EulerLean.Foundation.ACBarrierComparison
import EulerLean.Euler.RestartedIntervalFlow
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# An interior-local AC barrier on the original closed interval

Strict initial negativity and genuine closed continuity choose a small
positive starting time. Actual AC on compact INTERIOR intervals and
translation of the original coefficient/derivative then permit the
existing AC excursion comparison. Closed continuity supplies both
endpoints. No global AC, global derivative integrability, assigned jet,
endpoint derivative or change of the physical clock is assumed.
-/

noncomputable section
namespace EulerLean.InteriorACBarrierComparison
open Set Filter MeasureTheory
open scoped Topology

theorem nonpos {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T))
    (hlocal : ∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, a ≤ b →
      AbsolutelyContinuousOnInterval f a b)
    (hf0 : f 0 < 0)
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      0 < f t → deriv f t ≤ g t * f t) :
    ∀ t ∈ Icc (0 : ℝ) T, f t ≤ 0 := by
  have hInterior (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : f t ≤ 0 := by
    have hn : ∀ᶠ s in 𝓝[Icc (0 : ℝ) T] 0, f s < 0 :=
      (hf 0 ⟨le_rfl,hT⟩).eventually (gt_mem_nhds hf0)
    obtain ⟨δ,hδ,hneg⟩ := Metric.mem_nhdsWithin_iff.mp hn
    let a := min δ t / 2
    have ha0 : 0 < a := half_pos (lt_min hδ ht.1)
    have haδ : a < δ := (half_lt_self (lt_min hδ ht.1)).trans_le (min_le_left _ _)
    have hat : a < t := (half_lt_self (lt_min hδ ht.1)).trans_le (min_le_right _ _)
    have hAt : a + (t-a) = t := by ring
    have haT : a ∈ Ioo (0 : ℝ) T := ⟨ha0,hat.trans ht.2⟩
    have hfa : f a < 0 := hneg ⟨by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha0] using haδ,
      Ioo_subset_Icc_self haT⟩
    have hAC : AbsolutelyContinuousOnInterval (fun s => f (a+s)) 0 (t-a) :=
      Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
        (by simpa only [add_zero,hAt] using hlocal a haT t ht hat.le)
    have hgLoc : IntervalIntegrable g volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mpr
        (hg.mono_measure (Measure.restrict_mono (Icc_subset_Icc ha0.le ht.2.le) le_rfl))
    have hgShift : Integrable (fun s => g (a+s))
        ((volume : Measure ℝ).restrict (Icc 0 (t-a))) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr hat.le)).mp
        (by simpa only [sub_self] using hgLoc.comp_add_left a)
    have hShift : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 (t-a))),
        0 < f (a+s) → deriv (fun q => f (a+q)) s ≤ g (a+s) * f (a+s) := by
      simpa only [deriv_comp_const_add] using
        Flow.RestartedIntervalFlow.ae_time_shift ha0.le
          (show a+(t-a) ≤ T by linarith only [ht.2]) hbound
    have hComp := ACBarrierComparison.nonpos (sub_nonneg.mpr hat.le) hAC
      (by simpa only [add_zero] using hfa.le) hgShift hShift
    simpa only [hAt] using hComp (t-a) ⟨sub_nonneg.mpr hat.le,le_rfl⟩
  by_cases hT0 : T = 0
  · subst T
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simpa only [ht0] using hf0.le
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  intro t ht
  apply le_on_closure hInterior
  · simpa only [closure_Ioo hTpos.ne] using hf
  · exact continuousOn_const
  · simpa only [closure_Ioo hTpos.ne] using ht

end EulerLean.InteriorACBarrierComparison
