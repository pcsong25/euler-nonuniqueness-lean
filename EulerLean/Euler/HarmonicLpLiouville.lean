import EulerLean.Foundation.PlaneMeasure
import Mathlib.Analysis.Complex.Harmonic.Liouville
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Bounded harmonic functions with a genuine finite-Lp-sum representation

Primary mathlib Liouville proves constancy of an actual bounded entire
harmonic function. A separate Chebyshev argument proves that a nonzero
constant cannot equal a sum of two genuine finite-Lp functions almost
everywhere on a space of infinite measure: two positive superlevel sets
have finite measure and cannot cover that space modulo null sets.

The exponents may be different, and no L2 membership of the sum is assumed.
All norm finiteness comes from actual MemLp hypotheses. Harmonicity and
boundedness are explicit classical inputs; this module does not derive
them for a momentum residual or prove distributional Weyl regularity.
No private library proof is copied or imported.
-/

namespace EulerLean.Euler.HarmonicLpLiouville

open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal

/-- A constant represented by two actual finite-Lp functions must vanish
on an infinite-measure space. The exponents need only be positive and finite. -/
theorem constant_eq_zero_of_ae_eq_lp_sum
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (hμ : μ univ = ⊤) {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    {f g : α → E} (hf : MemLp f p μ) (hg : MemLp g q μ) {c : E}
    (heq : (fun _ : α => c) =ᵐ[μ] fun x => f x + g x) : c = 0 := by
  by_contra hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let ε : ℝ≥0 := ⟨‖c‖ / 2, by positivity⟩
  have hε : ε ≠ 0 := by
    apply ne_of_gt
    change 0 < ‖c‖ / 2
    positivity
  let A := {x : α | ε ≤ ‖f x‖₊}
  let B := {x : α | ε ≤ ‖g x‖₊}
  have hA : μ A < ⊤ := hf.meas_ge_lt_top hp0 hpt hε
  have hB : μ B < ⊤ := hg.meas_ge_lt_top hq0 hqt hε
  have hcover : ∀ᵐ x ∂μ, x ∈ (univ : Set α) → x ∈ A ∪ B := by
    filter_upwards [heq] with x hx _
    change ε ≤ ‖f x‖₊ ∨ ε ≤ ‖g x‖₊
    by_cases hfx : ε ≤ ‖f x‖₊
    · exact Or.inl hfx
    · right
      by_contra hgx
      have hfx' : ‖f x‖ < ‖c‖ / 2 := by exact_mod_cast lt_of_not_ge hfx
      have hgx' : ‖g x‖ < ‖c‖ / 2 := by exact_mod_cast lt_of_not_ge hgx
      have htriangle : ‖c‖ ≤ ‖f x‖ + ‖g x‖ := by rw [hx]; exact norm_add_le _ _
      linarith
  have hfinite : μ univ < ⊤ :=
    (measure_mono_ae hcover).trans_lt ((measure_union_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hB⟩))
  rw [hμ] at hfinite
  exact (lt_irrefl _ hfinite)

/-- Actual bounded harmonicity supplies constancy by the primary mathlib
theorem; the genuine Lp-sum representation then forces the constant to zero. -/
theorem harmonic_eq_zero_of_lp_sum {h f g : Plane → ℝ} {p q : ℝ≥0∞}
    (hh : HarmonicOnNhd h univ) (hb : Bornology.IsBounded (range h))
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    (hf : MemLp f p volume) (hg : MemLp g q volume)
    (heq : h =ᵐ[volume] fun x => f x + g x) : h = 0 := by
  have hconst := bounded_harmonic_on_complex_plane_is_constant h hh hb
  have hz : h 0 = 0 := constant_eq_zero_of_ae_eq_lp_sum
    (measure_univ_of_isAddLeftInvariant (volume : Measure Plane)) hp0 hpt hq0 hqt hf hg
    (by filter_upwards [heq] with x hx; exact (hconst 0 x).trans hx)
  exact funext fun x => (hconst x 0).trans hz

/-- Genuine global C2 regularity and an actual zero Laplacian discharge
classical harmonicity. No weak-to-classical regularity is assumed or claimed. -/
theorem eq_zero_of_contDiff_laplacian_eq_zero_lp_sum {h f g : Plane → ℝ} {p q : ℝ≥0∞}
    (hh : ContDiff ℝ 2 h) (hlap : ∀ x, Laplacian.laplacian h x = 0)
    (hb : Bornology.IsBounded (range h))
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    (hf : MemLp f p volume) (hg : MemLp g q volume)
    (heq : h =ᵐ[volume] fun x => f x + g x) : h = 0 := by
  apply harmonic_eq_zero_of_lp_sum (hb := hb) (hp0 := hp0) (hpt := hpt)
    (hq0 := hq0) (hqt := hqt) (hf := hf) (hg := hg) (heq := heq)
  intro x _
  exact ⟨hh.contDiffAt, Eventually.of_forall hlap⟩

end EulerLean.Euler.HarmonicLpLiouville
