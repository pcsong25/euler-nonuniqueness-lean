import EulerLean.Euler.BoundedMapCauchy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual bounded pointwise-continuous maps have continuous L1 classes

This finite-measure helper discharges approximate inverse-path continuity
without assigning an L1 continuity certificate or a temporal Lipschitz bound.
Every slice's genuine finite L1 membership is derived from its measurable
map and actual a.e. uniform bound. The stationary constant majorant is truly
integrable. Primary dominated convergence for the actual neighborhood filter
then proves continuity of the SAME L1 quotient classes.

The bound may have a different spatial null set at each time; no uncountable
intersection is used. Actual a.e. pointwise time continuity is an explicit
analytic input, which the canonical bounded Euler inverse maps satisfy by their
proved joint continuity. No limiting flow or inverse time-Lipschitz claim occurs.
-/

noncomputable section
namespace EulerLean.Euler.BoundedLpPathContinuity
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Actual pointwise time continuity and a true finite-measure bound give
continuous L1 classes, with genuine dominated convergence and finite norms. -/
theorem continuous_l1 {α I : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [PseudoMetricSpace I] {g : I → α → Plane} {B : ℝ} (_hB : 0 ≤ B)
    (hm : ∀ i, Measurable (g i)) (hb : ∀ i, ∀ᵐ x ∂μ, ‖g i x‖ ≤ B)
    (hct : ∀ᵐ x ∂μ, Continuous (fun i ↦ g i x)) :
    let hg : ∀ i, MemLp (g i) 1 μ := fun i ↦ MemLp.of_bound (hm i).aestronglyMeasurable B (hb i)
    Continuous (fun i ↦ (hg i).toLp (g i)) := by
  dsimp only
  let hg (i : I) : MemLp (g i) 1 μ := MemLp.of_bound (hm i).aestronglyMeasurable B (hb i)
  apply continuous_iff_continuousAt.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd (j : I) : Integrable (g j-g i) μ := memLp_one_iff_integrable.mp ((hg j).sub (hg i))
  have heq (j : I) : dist ((hg j).toLp (g j)) ((hg i).toLp (g i)) =
      ∫ x, ‖g j x-g i x‖ ∂μ := by
    rw [dist_eq_norm,← MemLp.toLp_sub (hg j) (hg i),Lp.norm_toLp,eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (hd j).aestronglyMeasurable]
    rfl
  have hlim : Tendsto (fun j ↦ ∫ x, ‖g j x-g i x‖ ∂μ) (𝓝 i) (𝓝 (∫ _x : α, (0:ℝ) ∂μ)) := by
    have hmeas (j : I) : AEStronglyMeasurable (fun x ↦ ‖g j x-g i x‖) μ :=
      ((hm j).aestronglyMeasurable.sub (hm i).aestronglyMeasurable).norm
    have hdom (j : I) : ∀ᵐ x ∂μ, ‖‖g j x-g i x‖‖ ≤ 2*B := by
      filter_upwards [hb j,hb i] with x hj hi
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans ((add_le_add hj hi).trans_eq (by ring))
    have hpoint : ∀ᵐ x ∂μ, Tendsto (fun j ↦ ‖g j x-g i x‖) (𝓝 i) (𝓝 0) := by
      filter_upwards [hct] with x hx
      simpa only [sub_self,norm_zero] using ((hx.tendsto i).sub
        (tendsto_const_nhds : Tendsto (fun _ : I ↦ g i x) (𝓝 i) (𝓝 (g i x)))).norm
    exact tendsto_integral_filter_of_dominated_convergence (fun _x ↦ 2*B)
      (Eventually.of_forall hmeas) (Eventually.of_forall hdom) (integrable_const _) hpoint
  simpa only [heq,integral_zero] using hlim

end EulerLean.Euler.BoundedLpPathContinuity
