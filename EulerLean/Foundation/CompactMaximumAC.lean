import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Actual absolute continuity of a compact maximum

Source: the support maximum argument on PDF page 80. Compactness and
continuity supply actual maximizing labels. A uniform increment estimate
against ONE actual AC control transfers through the maximum and the
primary epsilon-delta definition of AC. There is no assumed derivative
or absolute continuity of the maximum. The physical characteristic and
adapted-radius control must separately supply these concrete inputs.
-/

noncomputable section
namespace EulerLean.CompactMaximumAC

open Set

def maximum {E : Type*} (F : ℝ → E → ℝ) (K : Set E) (t : ℝ) : ℝ := sSup (F t '' K)

theorem maximum_attained {E : Type*} [TopologicalSpace E] {F : ℝ → E → ℝ} {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) {t : ℝ} (hF : ContinuousOn (F t) K) :
    ∃ x ∈ K, F t x = maximum F K t := by
  obtain ⟨x, hx, heq⟩ := (hK.image_of_continuousOn hF).sSup_mem (hne.image (F t))
  exact ⟨x, hx, heq⟩

theorem le_maximum {E : Type*} [TopologicalSpace E] {F : ℝ → E → ℝ} {K : Set E}
    (hK : IsCompact K) {t : ℝ} (hF : ContinuousOn (F t) K) {x : E} (hx : x ∈ K) :
    F t x ≤ maximum F K t :=
  le_csSup (hK.image_of_continuousOn hF).bddAbove (mem_image_of_mem _ hx)

/-- Genuine maximizing labels transfer a uniform two-time increment
bound, without a differentiability or uniqueness claim for maximizers. -/
theorem abs_maximum_sub_le {E : Type*} [TopologicalSpace E] {F : ℝ → E → ℝ} {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) {s t D : ℝ}
    (hs : ContinuousOn (F s) K) (ht : ContinuousOn (F t) K)
    (hbound : ∀ x ∈ K, |F s x - F t x| ≤ D) :
    |maximum F K s - maximum F K t| ≤ D := by
  obtain ⟨x, hx, hxs⟩ := maximum_attained hK hne hs
  obtain ⟨y, hy, hyt⟩ := maximum_attained hK hne ht
  have hxt := le_maximum hK ht hx
  have hys := le_maximum hK hs hy
  have hbx := (abs_le.mp (hbound x hx)).2
  have hby := (abs_le.mp (hbound y hy)).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform increments controlled by an actual AC path give genuine
AC of the compact maximum on the whole interval, including endpoints. -/
theorem absolutelyContinuous_maximum {E : Type*} [TopologicalSpace E]
    {F : ℝ → E → ℝ} {K : Set E} {a b : ℝ} {G : ℝ → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hF : ∀ t ∈ uIcc a b, ContinuousOn (F t) K)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (hbound : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, ∀ x ∈ K,
      |F s x - F t x| ≤ |G s - G t|) :
    AbsolutelyContinuousOnInterval (maximum F K) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := hG ε hε
  refine ⟨δ, hδ, fun S hS hlen => ?_⟩
  have hsum : (∑ i ∈ Finset.range S.1, dist (maximum F K (S.2 i).1) (maximum F K (S.2 i).2)) ≤
      ∑ i ∈ Finset.range S.1, dist (G (S.2 i).1) (G (S.2 i).2) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_maximum_sub_le hK hne (hF _ (hS.1 i hi).1) (hF _ (hS.1 i hi).2)
      (hbound _ (hS.1 i hi).1 _ (hS.1 i hi).2)
  exact hsum.trans_lt (hcontrol S hS hlen)

end EulerLean.CompactMaximumAC
