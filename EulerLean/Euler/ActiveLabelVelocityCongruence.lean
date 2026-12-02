import EulerLean.Euler.IntervalFlow
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual velocity congruence along active transported labels

The full spacetime skew map of an actual original-interval RLF preserves
measure. Initial and joint density AE measurability justify reverse
Fubini for exact transport, using genuine measurable modifications.
Eulerian field agreement only where the CURRENT density is nonzero then
pulls back to agreement along labels where the INITIAL density is nonzero.
One conull label set carries the actual AC, initial identity and modified
ODE, with almost-everywhere interior time quantifiers.

The same actual map X is retained. No velocity regularity, bound, global
field equality, auxiliary flow, global RLF congruence, or PDE law is
assumed or concluded. Joint velocity measurability is unnecessary once
the stated field agreement is genuinely spacetime AE. No uncountable
common spatial transport set is inferred. Zero-length intervals are
covered by the actual subtype/product measures and empty interior ODE.
-/

noncomputable section
namespace EulerLean.Flow.ActiveLabelVelocityCongruence

open Set Filter MeasureTheory Measure
open scoped Topology

-- This is the actual inherited Lebesgue measure, not a probability normalization.
attribute [local instance] Measure.Subtype.measureSpace

private instance finiteIntervalVolume (T : ℝ) :
    IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) T)) where
  measure_univ_lt_top := by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

theorem spacetime_measurePreserving {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y) :
    MeasurePreserving (fun p : Icc (0 : ℝ) T × ℂ => (p.1, X p.1.1 p.2))
      ((volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ))
      ((volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ)) :=
  (MeasurePreserving.id (volume : Measure (Icc (0 : ℝ) T))).skew_product
    (g := fun t : Icc (0 : ℝ) T => X t.1) hflow.measurable
    (Eventually.of_forall fun t => (hflow.inverse_at t.1 t.2).measurePreserving.map_eq)

theorem physical_spacetime_measurePreserving {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y) :
    MeasurePreserving (fun p : Icc (0 : ℝ) T × ℂ => ((p.1 : ℝ), X p.1.1 p.2))
      ((volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℂ)) := by
  have ht : MeasurePreserving ((↑) : Icc (0 : ℝ) T → ℝ)
      (volume : Measure (Icc (0 : ℝ) T)) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  exact (ht.prod (MeasurePreserving.id (volume : Measure ℂ))).comp
    (spacetime_measurePreserving hflow)

/-- The per-time exact transport identities become a genuine product-AE
identity only AFTER both sides have actual joint AE measurability. -/
theorem exactTransport_spacetime {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (htransport : ExactTransportOn T μ μ₀ X)
    (hμ₀ : AEMeasurable μ₀ volume)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℂ))) :
    ∀ᵐ p ∂((volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ)),
      μ p.1.1 (X p.1.1 p.2) = μ₀ p.2 := by
  let f : Icc (0 : ℝ) T × ℂ → ℝ := fun p => μ p.1.1 (X p.1.1 p.2)
  let g : Icc (0 : ℝ) T × ℂ → ℝ := fun p => μ₀ p.2
  have hf : AEMeasurable f ((volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ)) :=
    hμ.comp_quasiMeasurePreserving (physical_spacetime_measurePreserving hflow).quasiMeasurePreserving
  have hg : AEMeasurable g ((volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ)) :=
    hμ₀.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hslices : ∀ᵐ t ∂(volume : Measure (Icc (0 : ℝ) T)), ∀ᵐ a ∂(volume : Measure ℂ),
      hf.mk f (t, a) = hg.mk g (t, a) := by
    filter_upwards [ae_ae_of_ae_prod hf.ae_eq_mk, ae_ae_of_ae_prod hg.ae_eq_mk] with t ht ht'
    filter_upwards [ht, ht', htransport t t.property] with a ha ha' hta
    exact ha.symm.trans (hta.trans ha')
  have hm : hf.mk f =ᵐ[(volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ)] hg.mk g :=
    (ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).mpr hslices
  exact hf.ae_eq_mk.trans (hm.trans hg.ae_eq_mk.symm)

/-- Current-density field agreement pulls back to the SAME actual
trajectories of initially active labels, before changing their ODE jets. -/
theorem field_agreement_along_active_labels {T : ℝ} {u v X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (htransport : ExactTransportOn T μ μ₀ X)
    (hμ₀ : AEMeasurable μ₀ volume)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℂ)))
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℂ)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2 = v p.1 p.2) :
    ∀ᵐ a ∂(volume : Measure ℂ), μ₀ a ≠ 0 →
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), u t (X t a) = v t (X t a) := by
  have hpull := (physical_spacetime_measurePreserving hflow).quasiMeasurePreserving.ae hfield
  have hpair : ∀ᵐ p ∂((volume : Measure (Icc (0 : ℝ) T)).prod (volume : Measure ℂ)),
      μ₀ p.2 ≠ 0 → u p.1.1 (X p.1.1 p.2) = v p.1.1 (X p.1.1 p.2) := by
    filter_upwards [hpull, exactTransport_spacetime hflow htransport hμ₀ hμ] with p hp ht
    intro hactive
    apply hp
    rw [ht]
    exact hactive
  have hswap : ∀ᵐ p ∂((volume : Measure ℂ).prod (volume : Measure (Icc (0 : ℝ) T))),
      μ₀ p.1 ≠ 0 → u p.2.1 (X p.2.1 p.1) = v p.2.1 (X p.2.1 p.1) :=
    measurePreserving_swap.quasiMeasurePreserving.ae hpair
  filter_upwards [ae_ae_of_ae_prod hswap] with a ha
  intro hactive
  exact (ae_restrict_iff_subtype measurableSet_Icc).mpr (ha.mono fun _ ht => ht hactive)

/-- ONE conull label set retains the ORIGINAL common AC and initial
identity, and solves the actual v-ODE for every initially active label.
This conditional ODE is not a global regular-flow congruence theorem. -/
theorem active_trajectories {T : ℝ} {u v X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (htransport : ExactTransportOn T μ μ₀ X)
    (hμ₀ : AEMeasurable μ₀ volume)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℂ)))
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℂ)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2 = v p.1 p.2) :
    ∀ᵐ a ∂(volume : Measure ℂ),
      AbsolutelyContinuousOnInterval (fun t => X t a) 0 T ∧ X 0 a = a ∧
        (μ₀ a ≠ 0 → ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
          HasDerivAt (fun s => X s a) (v t (X t a)) t) := by
  filter_upwards [hflow.trajectories,
    field_agreement_along_active_labels hflow htransport hμ₀ hμ hfield] with a ha he
  refine ⟨ha.1, ha.2.1, ?_⟩
  intro hactive
  have he' := (he hactive).filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  filter_upwards [ha.2.2, he'] with t ht htv
  simpa only [htv] using ht

end EulerLean.Flow.ActiveLabelVelocityCongruence
