import EulerLean.Euler.RoughSobolevPointwise

/-!
# Genuine common-null Sobolev inequalities along two measure-preserving maps

Source PDF p.66 applies the SAME spatial exceptional set to both flow points,
then uses measure preservation and Fubini. This module proves that precise
quantifier transfer for any SFinite time measure, including actual interval
subtypes or restrictions. Each map is genuinely jointly measurable and
measure preserving at a.e. time. Only INDIVIDUAL skew-map measure preservation
is used; the pair of maps is never incorrectly treated as product preserving.

At each good time the same spatial null set pulls back separately through both
maps. Actual joint field/maximal-density measurability gives genuine joint
measurability of the resulting REAL inequality. Actual measurable modifications
are constructed BEFORE reverse Fubini; swapping the proved product-AE statement
then gives ONE common conull label set before a.e. time. A jointly measurable
family of the selected spatial null sets is neither assumed nor inferred.

The weak-Jacobian wrapper discharges the spatial Sobolev inequality by the
actual rough pointwise theorem. Joint AE measurability of the ORIGINAL field
and the LITERAL maximal norm density remains an explicit REGULARITY INPUT to
this analytic pullback leaf. It is not inferred from per-time measurability.
No derivative equation, cost-integrability, logarithmic bound, Sobolev flow
existence or uniform inverse-flow convergence is assumed as a conclusion.
-/

noncomputable section
namespace EulerLean.Euler.SobolevFlowPullback
open MeasureTheory Measure Set Filter
open scoped ENNReal Topology

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]

omit [SFinite μ] in
/-- Reverse Fubini for an actual jointly AE-measurable real inequality. Measurable
modifications are constructed before the reverse implication is applied. -/
theorem ae_prod_le_of_ae_slices {f g : A × Plane → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod volume))
    (hg : AEStronglyMeasurable g (μ.prod volume))
    (hfg : ∀ᵐ t ∂μ, ∀ᵐ x, f (t, x) ≤ g (t, x)) :
    ∀ᵐ p ∂μ.prod volume, f p ≤ g p := by
  have hslices : ∀ᵐ t ∂μ, ∀ᵐ x,
      hf.mk f (t, x) ≤ hg.mk g (t, x) := by
    filter_upwards [hfg, ae_ae_of_ae_prod hf.ae_eq_mk, ae_ae_of_ae_prod hg.ae_eq_mk]
      with t ht hft hgt
    filter_upwards [ht, hft, hgt] with x hx hfx hgx
    simpa only [← hfx, ← hgx] using hx
  have hm : ∀ᵐ p ∂μ.prod volume, hf.mk f p ≤ hg.mk g p :=
    (ae_prod_iff_ae_ae (measurableSet_le hf.stronglyMeasurable_mk.measurable
      hg.stronglyMeasurable_mk.measurable)).mpr hslices
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk, hm] with p hfp hgp hp
  simpa only [hfp, hgp] using hp

/-- The SAME spatial null set at each time pulls through BOTH maps. Actual joint
measurability and skew measure preservation justify Fubini BEFORE reversing the
quantifiers to one common conull set of labels and a.e. time. No joint family of
chosen null sets is assumed. -/
theorem ae_pointwise_bound_along_maps {u : A → Plane → Plane} {G : A → Plane → ℝ}
    {X Y : A → Plane → Plane} {C : ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) (μ.prod volume))
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume))
    (hXm : Measurable (Function.uncurry X)) (hYm : Measurable (Function.uncurry Y))
    (hX : ∀ᵐ t ∂μ, MeasurePreserving (X t) volume volume)
    (hY : ∀ᵐ t ∂μ, MeasurePreserving (Y t) volume volume)
    (hpoint : ∀ᵐ t ∂μ, ∃ s : Set Plane, MeasurableSet s ∧ volume s = 0 ∧
      ∀ x ∉ s, ∀ y ∉ s, ‖u t x - u t y‖ ≤ C * ‖x - y‖ * (G t x + G t y)) :
    ∀ᵐ a, ∀ᵐ t ∂μ,
      ‖u t (X t a) - u t (Y t a)‖ ≤
        C * ‖X t a - Y t a‖ * (G t (X t a) + G t (Y t a)) := by
  have hskewX : MeasurePreserving (fun p : A × Plane ↦ (p.1, X p.1 p.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product hXm (hX.mono fun _ ht ↦ ht.map_eq)
  have hskewY : MeasurePreserving (fun p : A × Plane ↦ (p.1, Y p.1 p.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product hYm (hY.mono fun _ ht ↦ ht.map_eq)
  have hL : AEStronglyMeasurable
      (fun p : A × Plane ↦ ‖u p.1 (X p.1 p.2) - u p.1 (Y p.1 p.2)‖) (μ.prod volume) :=
    ((hu.comp_measurePreserving hskewX).sub (hu.comp_measurePreserving hskewY)).norm
  have hR : AEStronglyMeasurable
      (fun p : A × Plane ↦ C * ‖X p.1 p.2 - Y p.1 p.2‖ *
        (G p.1 (X p.1 p.2) + G p.1 (Y p.1 p.2))) (μ.prod volume) :=
    (((hXm.sub hYm).norm.aestronglyMeasurable.const_mul C).mul
      ((hG.comp_measurePreserving hskewX).add (hG.comp_measurePreserving hskewY)))
  have hslices : ∀ᵐ t ∂μ, ∀ᵐ a,
      ‖u t (X t a) - u t (Y t a)‖ ≤
        C * ‖X t a - Y t a‖ * (G t (X t a) + G t (Y t a)) := by
    filter_upwards [hX, hY, hpoint] with t htX htY ht
    obtain ⟨s, _hsm, hs, hsp⟩ := ht
    have hsnot : ∀ᵐ z : Plane, z ∉ s := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hs
    filter_upwards [htX.quasiMeasurePreserving.ae hsnot,
      htY.quasiMeasurePreserving.ae hsnot] with a haX haY
    exact hsp _ haX _ haY
  have hprod := ae_prod_le_of_ae_slices hL hR hslices
  have hswap := measurePreserving_swap.quasiMeasurePreserving.ae hprod
  exact ae_ae_of_ae_prod hswap

/-- Genuine weak-Jacobian data discharge the per-time spatial inequality;
only actual joint measurability of the field and its literal maximal norm
density is supplied as the regularity needed for the spacetime pullback. -/
theorem ae_weak_gradient_bound_along_maps {u : A → Plane → Plane}
    {J : A → Plane → Plane →L[ℝ] Plane} {X Y : A → Plane → Plane}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u) (μ.prod volume))
    (hG : AEStronglyMeasurable
      (fun p : A × Plane ↦ PlaneMaximal.realCentered (fun z ↦ ‖J p.1 z‖ₑ) p.2) (μ.prod volume))
    (hXm : Measurable (Function.uncurry X)) (hYm : Measurable (Function.uncurry Y))
    (hX : ∀ᵐ t ∂μ, MeasurePreserving (X t) volume volume)
    (hY : ∀ᵐ t ∂μ, MeasurePreserving (Y t) volume volume)
    (hweak : ∀ᵐ t ∂μ, CanonicalWeakGradient.IsWeakJacobian (u t) (J t))
    (hup : ∀ᵐ t ∂μ, MemLp (u t) p volume)
    (hJ : ∀ᵐ t ∂μ, MemLp (J t) (ENNReal.ofReal q) volume) :
    ∀ᵐ a, ∀ᵐ t ∂μ,
      ‖u t (X t a) - u t (Y t a)‖ ≤ 8 * ‖X t a - Y t a‖ *
        (PlaneMaximal.realCentered (fun z ↦ ‖J t z‖ₑ) (X t a) +
          PlaneMaximal.realCentered (fun z ↦ ‖J t z‖ₑ) (Y t a)) := by
  apply ae_pointwise_bound_along_maps
    (G := fun t x ↦ PlaneMaximal.realCentered (fun z ↦ ‖J t z‖ₑ) x)
    hu hG hXm hYm hX hY
  filter_upwards [hweak, hup, hJ] with t hwt hut hJt
  exact RoughSobolevPointwise.exists_null_pointwise_weak_gradient hwt hp hut hq hJt

end EulerLean.Euler.SobolevFlowPullback
