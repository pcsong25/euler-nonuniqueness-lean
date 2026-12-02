import EulerLean.Patch.ShapeStatisticBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Genuine positive-time lower bound from an actual shape gap

Source PDF73, the displayed lower bound preceding the definition of
isolation radius. Actual finite-configuration derivative jets and their
common speed bound give displacement at most U*t from the SAME initial
configuration, by the primary Banach-valued mean value theorem. The two
actual configurations are therefore at distance at most 2*U*t.

The final theorem derives the required statistic estimate from the proved
physical source-box matching bound, then proves U>0 and the literal
h*d/(4*C*U) <= t with a positive lower bound. The U=0 and t=0 cases are
excluded by the genuine positive statistic gap, not by added hypotheses.
ONE dimensionless constant precedes every scale, time, path and speed.
The generic intermediate exposes the ordinary selected statistic bound;
that premise is discharged in the final source-data theorem. Its helpers
also allow the SAME previously selected matching constant to be reused.

Actual existence of the source finite families and the final ONE fixed
smooth observable remain separate Proposition6.10 obligations. No exit
time, crossing, displacement or time lower-bound oracle is input.
-/

noncomputable section
namespace EulerLean.Patch.ShapeStatisticExitTime
open Vortex Set

theorem configuration_displacement {b c v w : ℝ → Fin 4 → Plane} {t U : ℝ}
    (ht : 0 ≤ t) (hinit : b 0=c 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) t,HasDerivAt b (v s) s)
    (hc : ∀ s ∈ Icc (0 : ℝ) t,HasDerivAt c (w s) s)
    (hv : ∀ s ∈ Icc (0 : ℝ) t,‖v s‖ ≤ U)
    (hw : ∀ s ∈ Icc (0 : ℝ) t,‖w s‖ ≤ U) : ‖b t-c t‖ ≤ 2*U*t := by
  have hbD := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hb s hs).hasDerivWithinAt)
    (fun s hs => hv s (Ico_subset_Icc_self hs)) t (right_mem_Icc.mpr ht)
  have hcD := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hc s hs).hasDerivWithinAt)
    (fun s hs => hw s (Ico_subset_Icc_self hs)) t (right_mem_Icc.mpr ht)
  rw [sub_zero] at hbD hcD
  calc
    _ ≤ ‖b t-b 0‖+‖b 0-c t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖b t-b 0‖+‖c t-c 0‖ := by rw [hinit,norm_sub_rev (c 0) (c t)]
    _ ≤ _ := by linarith

theorem positive_time_of_gap {b c v w : ℝ → Fin 4 → Plane} {t U d C h : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d) (hC : 0 < C) (hh : 0 < h) (hinit : b 0=c 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) t,HasDerivAt b (v s) s)
    (hc : ∀ s ∈ Icc (0 : ℝ) t,HasDerivAt c (w s) s)
    (hv : ∀ s ∈ Icc (0 : ℝ) t,‖v s‖ ≤ U)
    (hw : ∀ s ∈ Icc (0 : ℝ) t,‖w s‖ ≤ U)
    (hgap : h/2 ≤ |ShapeStatistic.statistic d (b t)-ShapeStatistic.statistic d (c t)|)
    (hL : |ShapeStatistic.statistic d (b t)-ShapeStatistic.statistic d (c t)| ≤ C/d*‖b t-c t‖) :
    0 < U ∧ 0 < h*d/(4*C*U) ∧ h*d/(4*C*U) ≤ t := by
  have hD := configuration_displacement ht hinit hb hc hv hw
  have hU0 : 0 ≤ U := (norm_nonneg (v 0)).trans (hv 0 (left_mem_Icc.mpr ht))
  have hineq : h/2 ≤ C/d*(2*U*t) :=
    hgap.trans (hL.trans (mul_le_mul_of_nonneg_left hD (div_pos hC hd).le))
  have hU : 0 < U := by
    by_contra hn
    have he : U=0 := le_antisymm (le_of_not_gt hn) hU0
    rw [he,mul_zero,zero_mul,mul_zero] at hineq
    linarith
  refine ⟨hU,by positivity,?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 4*C*U)).mpr
  have hi := (le_div_iff₀ hd).mp (show h/2 ≤ (C*(2*U*t))/d by simpa only [div_mul_eq_mul_div] using hineq)
  nlinarith

theorem exists_source_time_lower_bound : ∃ C : ℝ, 0 < C ∧ ∀ {d c₀ h U t : ℝ},
    0 < d → 0 < c₀ → 0 < h → 0 ≤ t →
    ∀ b c v w : ℝ → Fin 4 → Plane, b 0=c 0 →
    (∀ s ∈ Icc (0 : ℝ) t,HasDerivAt b (v s) s) →
    (∀ s ∈ Icc (0 : ℝ) t,HasDerivAt c (w s) s) →
    (∀ s ∈ Icc (0 : ℝ) t,‖v s‖ ≤ U) →
    (∀ s ∈ Icc (0 : ℝ) t,‖w s‖ ≤ U) →
    (∀ i j : Fin 4, i ≠ j → c₀*d ≤ ‖b t i-b t j‖) →
    (∀ i j : Fin 4, i ≠ j → c₀*d ≤ ‖c t i-c t j‖) →
    |Intrinsic.A (ShapeStatistic.positiveAxis d (b t)) (ShapeStatistic.negativeAxis d (b t))-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d (b t)) (ShapeStatistic.negativeAxis d (b t))| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d (b t)) (ShapeStatistic.negativeAxis d (b t))| ≤ 1/8 →
    |Intrinsic.A (ShapeStatistic.positiveAxis d (c t)) (ShapeStatistic.negativeAxis d (c t))-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d (c t)) (ShapeStatistic.negativeAxis d (c t))| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d (c t)) (ShapeStatistic.negativeAxis d (c t))| ≤ 1/8 →
    h/2 ≤ |ShapeStatistic.statistic d (b t)-ShapeStatistic.statistic d (c t)| →
    0 < U ∧ 0 < h*d/(4*C*U) ∧ h*d/(4*C*U) ≤ t := by
  obtain ⟨C,hC,hMatch⟩ := ShapeStatisticBounds.exists_matching_bound
  refine ⟨C,hC,?_⟩
  intro d c₀ h U t hd hc₀ hh ht b c v w hinit hb hc hv hw hbs hcs hbA hbU hbV hcA hcU hcV hgap
  have hL := hMatch hd hc₀ (b t) (c t) hbs hcs hbA hbU hbV hcA hcU hcV
    (Equiv.refl _) (fun _=>rfl)
  exact positive_time_of_gap ht hd hC hh hinit hb hc hv hw hgap hL

end EulerLean.Patch.ShapeStatisticExitTime
