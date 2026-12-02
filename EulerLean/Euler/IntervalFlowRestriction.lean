import EulerLean.Euler.IntervalFlow
import EulerLean.Euler.OsgoodModulus

/-!
# Restriction to an original physical subinterval

All maps, densities and fields are literally unchanged. The initial
subinterval may have length zero. Actual RLF/transport, product AE
measurability, field bounds and nonnegative integrable budgets restrict
to [0,S] with 0<=S<=T. There is no normalization, velocity scaling,
piecewise extension or replacement of any globally defined derivative.
-/

namespace EulerLean.Flow

open Set Filter MeasureTheory
open scoped Topology

theorem IsInvertibleRegularLagrangianFlowOn.restrict {T S : ℝ}
    {u X Y : ℝ → ℂ → ℂ} (h : IsInvertibleRegularLagrangianFlowOn T u X Y)
    (hS : 0 ≤ S) (hST : S ≤ T) : IsInvertibleRegularLagrangianFlowOn S u X Y := by
  have hT : 0 ≤ T := hS.trans hST
  refine ⟨?_, fun t ht => h.inverse_at t ⟨ht.1, ht.2.trans hST⟩, ?_⟩
  · have hc : Continuous (fun p : Icc (0 : ℝ) S × ℂ =>
        ((⟨p.1.1, p.1.2.1, p.1.2.2.trans hST⟩ : Icc (0 : ℝ) T), p.2)) := by fun_prop
    exact h.measurable.comp hc.measurable
  · filter_upwards [h.trajectories] with x hx
    refine ⟨hx.1.mono ?_, hx.2.1, hx.2.2.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hST) le_rfl))⟩
    rw [uIcc_of_le hS, uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl hST

theorem ExactTransportOn.restrict {T S : ℝ} {w : ℝ → ℂ → ℝ} {w₀ : ℂ → ℝ}
    {X : ℝ → ℂ → ℂ} (h : ExactTransportOn T w w₀ X) (hST : S ≤ T) :
    ExactTransportOn S w w₀ X :=
  fun t ht => h t ⟨ht.1, ht.2.trans hST⟩

end EulerLean.Flow

namespace EulerLean.Euler.IntervalFlowRestriction

open Set Filter MeasureTheory
open scoped Topology

theorem absolutelyContinuous_restrict {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {T S : ℝ} (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hS : 0 ≤ S) (hST : S ≤ T) : AbsolutelyContinuousOnInterval f 0 S := by
  apply hf.mono
  rw [uIcc_of_le hS, uIcc_of_le (hS.trans hST)]
  exact Icc_subset_Icc le_rfl hST

/-- Product measure domination restricts actual joint AE measurability;
no inference from separate per-time measurable representatives is used. -/
theorem aestronglyMeasurable_spacetime_restrict {E : Type*} [TopologicalSpace E]
    {f : ℝ × ℂ → E} {T S : ℝ}
    (hf : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℂ)))
    (hST : S ≤ T) : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure ℂ)) :=
  hf.mono_measure (Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hST) le_rfl) le_rfl)

theorem continuousOn_spacetime_restrict {E : Type*} [TopologicalSpace E]
    {f : ℝ × ℂ → E} {T S : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) T ×ˢ univ)) (hST : S ≤ T) :
    ContinuousOn f (Icc (0 : ℝ) S ×ˢ univ) :=
  hf.mono (Set.prod_mono (Icc_subset_Icc le_rfl hST) subset_rfl)

theorem speed_restrict {T S U : ℝ} {u : ℝ → ℂ → ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U) (hST : S ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) S, ∀ x, ‖u t x‖ ≤ U :=
  fun t ht => h t ⟨ht.1, ht.2.trans hST⟩

theorem osgood_modulus_restrict {T S A C : ℝ} {u : ℝ → ℂ → ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖u t x - u t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖) (hST : S ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) S, ∀ x y, ‖x - y‖ ≤ A →
      ‖u t x - u t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖ :=
  fun t ht => h t ⟨ht.1, ht.2.trans hST⟩

theorem integrable_restrict {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T S : ℝ}
    (hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 T))) (hST : S ≤ T) :
    Integrable f ((volume : Measure ℝ).restrict (Icc 0 S)) :=
  hf.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hST) le_rfl)

/-- Genuine nonnegativity makes the original-time scalar budget valid
on every initial subinterval, including [0,0]. All integrals are real. -/
theorem nonneg_budget_restrict {f : ℝ → ℝ} {T S C0 : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (hf : Integrable f ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ f t)
    (hb : (∫ t in 0..T, f t) ≤ C0) :
    Integrable f ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), 0 ≤ f t) ∧
      0 ≤ (∫ t in 0..S, f t) ∧ (∫ t in 0..S, f t) ≤ C0 := by
  have hSdom : (volume : Measure ℝ).restrict (Icc 0 S) ≤ volume.restrict (Icc 0 T) := Measure.restrict_mono
    (Icc_subset_Icc le_rfl hST) le_rfl
  have hnS := hn.filter_mono (ae_mono hSdom)
  have hi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hS.trans hST)).mpr hf
  refine ⟨integrable_restrict hf hST, hnS, intervalIntegral.integral_nonneg_of_ae_restrict hS hnS, ?_⟩
  exact (intervalIntegral.integral_mono_interval le_rfl hS hST
    (hn.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))) hi).trans hb

end EulerLean.Euler.IntervalFlowRestriction
