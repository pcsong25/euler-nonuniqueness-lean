import EulerLean.Patch.ClippedScalarRadius
import EulerLean.Patch.SupportRadiusComparison

/-!
# Characteristic comparison from genuine clipped excursion jets

Source: the scalar support comparison on PDF page 80. The raw radius
may visit zero and need not be AC. Its actual even power is AC, which
proves AC of the positive clip. The input jet is that of the CLIPPED
characteristic on a strict barrier excursion. The actual rate of its
derivative value is used only where the raw radius exceeds the barrier.

The exact clipped-root identity connects those two excursion predicates
and identifies their values. Actual AC scalar comparison then gives the
all-label bound. No raw-radius derivative, maximum derivative, hitting
time or support conclusion is assumed.
-/

noncomputable section
namespace EulerLean.Patch.ClippedCharacteristicComparison

open Set Filter MeasureTheory ClippedScalarRadius
open scoped Topology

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
    (hjet : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ K,
      B t < clippedRoot δ (r t x ^ 24) →
        HasDerivAt (fun s => clippedRoot δ (r s x ^ 24)) (q t x) t)
    (hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ K,
      B t < r t x → q t x ≤ SupportRadiusComparison.rate C η (spre + t) (H t) (k t) (r t x))
    (hBarrier : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      SupportRadiusComparison.rate C η (spre + t) (H t) (k t) (B t) ≤ deriv B t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, r t x ≤ B t := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  intro t ht x hx
  let f := fun s => clippedRoot δ (r s x ^ 24)
  have hAC : AbsolutelyContinuousOnInterval f 0 T :=
    absolutelyContinuous_clippedRoot hT hδ (hPower x hx)
  have hf0 : f 0 ≤ B 0 := by
    rw [show f 0 = max δ (r 0 x) from clippedRoot_pow hδ (hr 0 x)]
    exact max_le (hδB 0 hz) (hinit x hx)
  have hfstop (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : f s ≤ 1 := by
    rw [show f s = max δ (r s x) from clippedRoot_pow hδ (hr s x)]
    exact max_le hδ1 (hstop s hs x hx)
  have hfRate : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      B s < f s → deriv f s ≤ SupportRadiusComparison.rate C η (spre + s) (H s) (k s) (f s) := by
    filter_upwards [hjet, hRate, ae_restrict_mem measurableSet_Ioo] with s hjs hrs hsm
    intro hexc
    have hphysical : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hsm
    have hbr : B s < r s x :=
      radius_lt_of_barrier_lt hδ (hr s x) (hδB s hphysical) hexc
    have heq : f s = r s x := by
      rw [show f s = max δ (r s x) from clippedRoot_pow hδ (hr s x)]
      exact max_eq_right ((hδB s hphysical).trans hbr.le)
    rw [(hjs x hx hexc).deriv, heq]
    exact hrs x hx hbr
  have hbound := SupportRadiusComparison.le_barrier hT hC hη hAC hB hf0
    (fun s hs => hδ.trans_le (hδB s hs)) hfstop hki hk hfRate hBarrier
  exact (show r t x ≤ f t from by
    rw [show f t = max δ (r t x) from clippedRoot_pow hδ (hr t x)]
    exact le_max_right _ _).trans (hbound t ht)

end EulerLean.Patch.ClippedCharacteristicComparison
