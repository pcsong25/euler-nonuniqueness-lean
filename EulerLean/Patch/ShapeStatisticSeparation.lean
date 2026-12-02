import EulerLean.Patch.ShapeStatisticBounds

/-!
# Actual same-sign isolation from the source shape-statistic gap

Source PDF73, after (6.21). If every perturbed centroid were within a
small radius of a reference centroid of the same sign, choose those
actual assignments. True internal separation makes the assignment
injective; finiteness makes it an actual permutation preserving the
original circulation signs. The genuine configuration displacement bound
and the proved shape-statistic estimate then contradict the actual gap.

The final theorem derives this using the uniform constant already proved
from physical coordinates. It uses the literal source radius
min(c0*d/16,h*d/(32*C),1/8), proves positivity and its upper bound, and
returns an actual centroid separated from EVERY reference centroid of
its sign. No assignment, permutation, isolation or Lipschitz certificate
is supplied to that theorem. The scalar generic helper exposes its
ordinary analytic hypotheses, which the final theorem discharges.

Actual finite instability families, a uniform positive exit time, patch
support shrinkage and ONE fixed smooth signed observable remain separate
steps of Proposition6.10. No such conclusion is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.ShapeStatisticSeparation
open Vortex Set

theorem matching_of_all_close {b c : Fin 4 → Plane} {s δ : ℝ}
    (hsep : ∀ i j : Fin 4, i ≠ j → s ≤ ‖b i-b j‖) (hδ : 2*δ < s)
    (hclose : ∀ i : Fin 4, ∃ j : Fin 4,
      ConfigurationField.strength j=ConfigurationField.strength i ∧ ‖b i-c j‖ ≤ δ) :
    ∃ π : Equiv.Perm (Fin 4),
      (∀ i, ConfigurationField.strength (π i)=ConfigurationField.strength i) ∧
      ‖b-(fun i=>c (π i))‖ ≤ δ := by
  choose f hfSign hfDist using hclose
  have hfInj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hb := hsep i j hne
    have hh : ‖b i-b j‖ ≤ 2*δ := by
      calc
        _ ≤ ‖b i-c (f i)‖+‖c (f i)-b j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖b i-c (f i)‖+‖b j-c (f j)‖ := by rw [hij,norm_sub_rev (c (f j)) (b j)]
        _ ≤ _ := by linarith [hfDist i,hfDist j]
    linarith
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective f ⟨hfInj,Finite.surjective_of_injective hfInj⟩
  refine ⟨π,hfSign,?_⟩
  exact (pi_norm_le_iff_of_nonempty _).mpr hfDist

theorem exists_isolated_of_statistic_gap {b c : Fin 4 → Plane} {s δ d C γ : ℝ}
    (hd : 0 < d) (hC : 0 < C)
    (hsep : ∀ i j : Fin 4, i ≠ j → s ≤ ‖b i-b j‖) (hδ : 2*δ < s)
    (hsmall : C/d*δ < γ)
    (hgap : γ ≤ |ShapeStatistic.statistic d b-ShapeStatistic.statistic d c|)
    (hmatching : ∀ π : Equiv.Perm (Fin 4),
      (∀ i, ConfigurationField.strength (π i)=ConfigurationField.strength i) →
      |ShapeStatistic.statistic d b-ShapeStatistic.statistic d c| ≤ C/d*‖b-(fun i=>c (π i))‖) :
    ∃ i : Fin 4, ∀ j : Fin 4,
      ConfigurationField.strength j=ConfigurationField.strength i → δ < ‖b i-c j‖ := by
  by_contra hno
  have hclose : ∀ i : Fin 4, ∃ j : Fin 4,
      ConfigurationField.strength j=ConfigurationField.strength i ∧ ‖b i-c j‖ ≤ δ := by
    intro i
    by_contra hn
    apply hno
    refine ⟨i,?_⟩
    intro j hs
    apply lt_of_not_ge
    intro hh
    exact hn ⟨j,hs,hh⟩
  obtain ⟨π,hπ,hπD⟩ := matching_of_all_close hsep hδ hclose
  have hh := (hmatching π hπ).trans (mul_le_mul_of_nonneg_left hπD (div_pos hC hd).le)
  linarith

def isolationRadius (c₀ d h C : ℝ) : ℝ := min (c₀*d/16) (min (h*d/(32*C)) (1/8))

theorem exists_uniform_isolation : ∃ C : ℝ, 0 < C ∧ ∀ {d c₀ h : ℝ},
    0 < d → 0 < c₀ → 0 < h → ∀ b c : Fin 4 → Plane,
    (∀ i j : Fin 4, i ≠ j → c₀*d ≤ ‖b i-b j‖) →
    (∀ i j : Fin 4, i ≠ j → c₀*d ≤ ‖c i-c j‖) →
    |Intrinsic.A (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)| ≤ 1/8 →
    |Intrinsic.A (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)| ≤ 1/8 →
    h/2 ≤ |ShapeStatistic.statistic d b-ShapeStatistic.statistic d c| →
    0 < isolationRadius c₀ d h C ∧ isolationRadius c₀ d h C ≤ 1/8 ∧
      ∃ i : Fin 4, ∀ j : Fin 4,
        ConfigurationField.strength j=ConfigurationField.strength i →
          isolationRadius c₀ d h C < ‖b i-c j‖ := by
  obtain ⟨C,hC,hMatch⟩ := ShapeStatisticBounds.exists_matching_bound
  refine ⟨C,hC,?_⟩
  intro d c₀ h hd hc₀ hh b c hbs hcs hbA hbU hbV hcA hcU hcV hgap
  have hδ : 0 < isolationRadius c₀ d h C := by
    exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδc : isolationRadius c₀ d h C ≤ c₀*d/16 := min_le_left _ _
  have hδh : isolationRadius c₀ d h C ≤ h*d/(32*C) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : isolationRadius c₀ d h C ≤ 1/8 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hδ,hδ1,?_⟩
  apply exists_isolated_of_statistic_gap hd hC hbs
  · nlinarith [mul_pos hc₀ hd]
  · calc
      _ ≤ C/d*(h*d/(32*C)) := mul_le_mul_of_nonneg_left hδh (div_pos hC hd).le
      _ = h/32 := by field_simp
      _ < h/2 := by linarith
  · exact hgap
  · exact hMatch hd hc₀ b c hbs hcs hbA hbU hbV hcA hcU hcV

end EulerLean.Patch.ShapeStatisticSeparation
