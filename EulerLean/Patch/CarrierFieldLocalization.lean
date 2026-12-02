import EulerLean.Patch.ClusterSupportTube
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Genuine spacetime field localization on actual density carriers

Sectionwise almost-everywhere carrier information is promoted to a
product-AE assertion only after replacing the jointly AE measurable
density by an actual measurable representative. Reverse Fubini applies
to that representative and the given OPEN neighborhood. The original
density is restored by its product-AE equality with the representative.

The field equality then uses only pointwise decomposition and open-set
agreement. Neither velocity measurability nor positivity, flow regularity,
support propagation or a common spatial conull set for all times is
assumed. Moving-center continuity is needed to CONSTRUCT the open
neighborhood elsewhere; the carrier implication here uses its actual
tube inclusion directly. Singleton and empty physical intervals are
covered by the same restricted product measures.
-/

noncomputable section
namespace EulerLean.Patch.CarrierFieldLocalization

open Set Filter MeasureTheory Measure
open scoped Topology

/-- Reverse Fubini is justified for a genuine measurable predicate,
before returning to the original density representative. -/
theorem ae_mem_open_of_sections {T : ℝ} {μ : ℝ → Plane → ℝ}
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {N : Set (ℝ × Plane)} (hN : IsOpen N)
    (hsections : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ t x ≠ 0 → (t, x) ∈ N) :
    ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → p ∈ N := by
  let f := Function.uncurry μ
  have hp : MeasurableSet {p : ℝ × Plane | hμ.mk f p = 0 ∨ p ∈ N} :=
    (measurableSet_eq_fun hμ.measurable_mk measurable_const).union hN.measurableSet
  have hslices : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      ∀ᵐ x ∂(volume : Measure Plane), hμ.mk f (t, x) = 0 ∨ (t, x) ∈ N := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ae_of_ae_prod hμ.ae_eq_mk] with t ht heq
    filter_upwards [heq, hsections t ht] with x hx hs
    by_cases hz : μ t x = 0
    · exact Or.inl (hx.symm.trans hz)
    · exact Or.inr (hs hz)
  have hm : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      hμ.mk f p = 0 ∨ p ∈ N := (ae_prod_iff_ae_ae hp).mpr hslices
  filter_upwards [hμ.ae_eq_mk, hm] with p heq hp
  intro hn
  exact hp.resolve_left (fun hz => hn (heq.trans hz))

/-- Actual active-set agreement requires no measurability of the fields:
the measurable density carrier supplies the product-AE localization. -/
theorem field_agreement_of_sections {T : ℝ} {μ : ℝ → Plane → ℝ}
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {N : Set (ℝ × Plane)} (hN : IsOpen N)
    (hsections : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ t x ≠ 0 → (t, x) ∈ N)
    {u base : ℝ → Plane → Plane} {V W : ℝ × Plane → Plane}
    (hEq : EqOn W V N)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, u t x = base t x + V (t, x)) :
    ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2 = base p.1 p.2 + W p := by
  have ht : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      p.1 ∈ Icc (0 : ℝ) T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [ht, ae_mem_open_of_sections hμ hN hsections] with p hpt hp
  intro hn
  rw [hfield p.1 hpt p.2, hEq (hp hn)]

/-- Sectionwise closed-ball carriers and the actual moving-tube inclusion
give genuine product-AE field agreement for EACH original component. -/
theorem field_agreement_of_carrier {ι : Type*} {T R r : ℝ}
    {b : ι → ℝ → Plane} {μ : ι → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b i t) R → μ i t x = 0)
    (hRr : R ≤ r) {N : Set (ℝ × Plane)} (hN : IsOpen N)
    (hTube : ClusterSupportTube.tube b T r ⊆ N)
    {u base : ℝ → Plane → Plane} {V W : ℝ × Plane → Plane}
    (hEq : EqOn W V N)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, u t x = base t x + V (t, x)) :
    ∀ i, ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ i p.1 p.2 ≠ 0 → u p.1 p.2 = base p.1 p.2 + W p := by
  intro i
  apply field_agreement_of_sections (hμ i) hN _ hEq hfield
  intro t ht
  filter_upwards [hsupport t ht i] with x hx
  intro hn
  have hxR : x ∈ Metric.closedBall (b i t) R := by_contra fun hout => hn (hx hout)
  exact hTube (ClusterSupportTube.mem_tube b i ht
    (Metric.closedBall_subset_closedBall hRr hxR))

/-- Finitely many components share ONE spacetime conull set. This is
not an uncountable common spatial set indexed by physical time. -/
theorem field_agreement_of_carrier_all {ι : Type*} [Finite ι] {T R r : ℝ}
    {b : ι → ℝ → Plane} {μ : ι → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b i t) R → μ i t x = 0)
    (hRr : R ≤ r) {N : Set (ℝ × Plane)} (hN : IsOpen N)
    (hTube : ClusterSupportTube.tube b T r ⊆ N)
    {u base : ℝ → Plane → Plane} {V W : ℝ × Plane → Plane}
    (hEq : EqOn W V N)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, u t x = base t x + V (t, x)) :
    ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      ∀ i, μ i p.1 p.2 ≠ 0 → u p.1 p.2 = base p.1 p.2 + W p :=
  ae_all_iff.mpr (field_agreement_of_carrier hμ hsupport hRr hN hTube hEq hfield)

end EulerLean.Patch.CarrierFieldLocalization
