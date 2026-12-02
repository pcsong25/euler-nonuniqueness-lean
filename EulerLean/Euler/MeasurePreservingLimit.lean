import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Measure preservation from genuine forward and inverse limits

Fatou on open sets shows that an a.e. pointwise limit of measure-preserving
maps cannot increase an outer regular target measure. Applying this to
both forward and inverse maps recovers equality from their true inverse
identities. No finite-volume hypothesis or preservation assumption on the
limiting maps is needed. Constructing the approximations and proving their
convergence remain separate obligations.
-/

namespace EulerLean.Euler.MeasurePreservingLimit

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

theorem map_le_of_ae_tendsto
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [ν.OuterRegular]
    {f : α → β} {fn : ℕ → α → β}
    (hf : Measurable f) (hn : ∀ n, MeasurePreserving (fn n) μ ν)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    μ.map f ≤ ν := by
  have hopen (U : Set β) (hU : IsOpen U) : μ.map f U ≤ ν U := by
    let F : ℕ → α → ℝ≥0∞ := fun n => (fn n ⁻¹' U).indicator 1
    have hF (n : ℕ) : Measurable (F n) :=
      measurable_const.indicator (hU.measurableSet.preimage (hn n).measurable)
    have hbound : ∀ᵐ x ∂μ,
        (f ⁻¹' U).indicator (1 : α → ℝ≥0∞) x ≤
          liminf (fun n => F n x) atTop := by
      filter_upwards [hlim] with x hx
      by_cases hfx : f x ∈ U
      · rw [indicator_of_mem (show x ∈ f ⁻¹' U from hfx)]
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hx.eventually (hU.mem_nhds hfx)] with n hnU
        change (1 : ℝ≥0∞) ≤ (fn n ⁻¹' U).indicator 1 x
        rw [indicator_of_mem (show x ∈ fn n ⁻¹' U from hnU)]
        exact le_rfl
      · simp [hfx]
    calc
      μ.map f U = ∫⁻ x, (f ⁻¹' U).indicator (1 : α → ℝ≥0∞) x ∂μ := by
        rw [Measure.map_apply hf hU.measurableSet,
          lintegral_indicator_one (hU.measurableSet.preimage hf)]
      _ ≤ ∫⁻ x, liminf (fun n => F n x) atTop ∂μ := lintegral_mono_ae hbound
      _ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := lintegral_liminf_le hF
      _ = ν U := by
        have heq (n : ℕ) : (∫⁻ x, F n x ∂μ) = ν U := by
          dsimp only [F]
          rw [lintegral_indicator_one
            (hU.measurableSet.preimage (hn n).measurable)]
          exact (hn n).measure_preimage hU.measurableSet.nullMeasurableSet
        simp_rw [heq]
        simp
  apply Measure.le_iff.mpr
  intro s _
  rw [s.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
  exact (measure_mono hsU).trans (hopen U hU)

theorem measurePreserving_of_map_le_inverse
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → α}
    (hf : Measurable f) (hg : Measurable g)
    (hfg : RightInverse g f) (hlef : μ.map f ≤ μ) (hleg : μ.map g ≤ μ) :
    MeasurePreserving f μ μ := by
  refine ⟨hf, le_antisymm hlef ?_⟩
  calc
    μ = (μ.map g).map f := by rw [Measure.map_map hf hg, hfg.comp_eq_id, Measure.map_id]
    _ ≤ μ.map f := Measure.map_mono hleg hf

theorem measurePreserving_of_ae_tendsto_inverse
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [μ.OuterRegular] {f g : α → α} {fn gn : ℕ → α → α}
    (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ n, MeasurePreserving (fn n) μ μ)
    (hgn : ∀ n, MeasurePreserving (gn n) μ μ)
    (hflim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hglim : ∀ᵐ x ∂μ, Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    (hfg : RightInverse g f) : MeasurePreserving f μ μ :=
  measurePreserving_of_map_le_inverse hf hg hfg
    (map_le_of_ae_tendsto hf hfn hflim) (map_le_of_ae_tendsto hg hgn hglim)

end EulerLean.Euler.MeasurePreservingLimit
