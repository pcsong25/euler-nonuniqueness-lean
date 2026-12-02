import EulerLean.Patch.ClippedScalarRadius
import EulerLean.Patch.SupportRadiusComparison

/-!
# Actual clipped-label comparison without differentiating a maximizer

Source: the support comparison on PDF page 80. Each literal radius may
visit zero. Its genuine even power is AC, and a positive clip gives an
actual AC scalar for comparison. On a positive barrier excursion the
clip agrees locally with the actual radius and inherits its true jet.
The resulting all-label bound transfers to the actual compact maximum
by attainment. Actual physical jets and their quantitative rate must be
supplied by the separately proved transported-characteristic estimates.
-/

noncomputable section
namespace EulerLean.Patch.ClippedLabelComparison

open Set Filter MeasureTheory ClippedScalarRadius
open scoped Topology

/-- The radius itself need not be AC or differentiable at center labels.
Its even power and its actual off-center excursion jets suffice. -/
theorem labels_le {A : Type*} {K : Set A} {r q : ℝ → A → ℝ}
    {B k H : ℝ → ℝ} {T C η spre δ : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : ∀ t x, 0 ≤ r t x)
    (hPower : ∀ x ∈ K, AbsolutelyContinuousOnInterval (fun t => r t x ^ 24) 0 T)
    (hB : AbsolutelyContinuousOnInterval B 0 T)
    (hδB : ∀ t ∈ Icc (0 : ℝ) T, δ ≤ B t)
    (hinit : ∀ x ∈ K, r 0 x ≤ B 0)
    (hstop : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, r t x ≤ 1)
    (hki : Integrable k ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hk : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), 0 ≤ k t)
    (hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ K,
      B t < r t x → HasDerivAt (fun s => r s x) (q t x) t ∧
        q t x ≤ SupportRadiusComparison.rate C η (spre + t) (H t) (k t) (r t x))
    (hBarrier : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      SupportRadiusComparison.rate C η (spre + t) (H t) (k t) (B t) ≤ deriv B t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, r t x ≤ B t := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  intro t ht x hx
  let f := fun s => clippedRoot δ (r s x ^ 24)
  have hAC : AbsolutelyContinuousOnInterval f 0 T := absolutelyContinuous_clippedRoot hT hδ (hPower x hx)
  have hf0 : f 0 ≤ B 0 := by
    rw [show f 0 = max δ (r 0 x) from clippedRoot_pow hδ (hr 0 x)]
    exact max_le (hδB 0 hz) (hinit x hx)
  have hfstop (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : f s ≤ 1 := by
    rw [show f s = max δ (r s x) from clippedRoot_pow hδ (hr s x)]
    exact max_le hδ1 (hstop s hs x hx)
  have hfRate : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      B s < f s → deriv f s ≤ SupportRadiusComparison.rate C η (spre + s) (H s) (k s) (f s) := by
    filter_upwards [hRate, ae_restrict_mem measurableSet_Ioo] with s hs hsm
    intro hexc
    have hsm' : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hsm
    have hbr : B s < r s x := radius_lt_of_barrier_lt hδ (hr s x) (hδB s hsm') hexc
    have hd := (hs x hx hbr).1
    have hclip := hasDerivAt_clippedRoot_of_radius_jet hδ (fun v => hr v x) (hδB s hsm') hexc hd
    have heq : f s = r s x := by
      rw [show f s = max δ (r s x) from clippedRoot_pow hδ (hr s x)]
      exact max_eq_right ((hδB s hsm').trans hbr.le)
    rw [hclip.2.2.deriv, heq]
    exact (hs x hx hbr).2
  have hfbound := SupportRadiusComparison.le_barrier hT hC hη hAC hB hf0
    (fun s hs => hδ.trans_le (hδB s hs)) hfstop hki hk hfRate hBarrier
  exact (show r t x ≤ f t from by rw [show f t = max δ (r t x) from clippedRoot_pow hδ (hr t x)]; exact le_max_right _ _).trans (hfbound t ht)

/-- This uses actual compact attainment only. No derivative of a
chosen maximizer, maximum jet or last crossing is needed. -/
theorem maximum_le {A : Type*} [TopologicalSpace A] {K : Set A} {r : ℝ → A → ℝ} {B : ℝ → ℝ}
    {T : ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (r t) K)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, r t x ≤ B t) :
    ∀ t ∈ Icc (0 : ℝ) T, CompactMaximumAC.maximum r K t ≤ B t := by
  intro t ht
  obtain ⟨x, hx, heq⟩ := CompactMaximumAC.maximum_attained hK hne (hcont t ht)
  rw [← heq]
  exact hbound t ht x hx

end EulerLean.Patch.ClippedLabelComparison
