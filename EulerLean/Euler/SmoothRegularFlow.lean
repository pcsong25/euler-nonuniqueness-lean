import EulerLean.Euler.SmoothFlowMeasure
import EulerLean.Euler.Flow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# An actual invertible regular Lagrangian flow for a smooth prescribed field

The maps are the constructed forward and reverse flows, with no choice of a
measure-preservation certificate or variational identity. Joint continuity
on the physical time slab supplies the required measurable map. Every label
has a C¹, hence absolutely continuous, trajectory and satisfies the ordinary
ODE even at the interval endpoints. No Euler self-consistency or rough-field
measure-preservation assertion is made.
-/

noncomputable section

namespace EulerLean.Euler.SmoothRegularFlow

open Set Filter MeasureTheory PDE.Analysis.ODE
open scoped NNReal Topology

/-- The actual flow from physical time zero. -/
def forward (v : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  flowOn v 0 1 t 0 x

/-- The actual flow back to physical time zero. -/
def inverse (v : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  flowOn v 0 1 0 t x

variable {v : ℝ → Plane → Plane} {Dv : ℝ → Plane → Plane →L[ℝ] Plane} {K : ℝ≥0}

/-- Joint continuity is proved on the time subtype required by the flow
interface. No global measurability outside the physical slab is needed. -/
theorem continuous_forward (hv : IsC1FieldOn v Dv 0 1 K) :
    Continuous (fun p : Icc (0 : ℝ) 1 × Plane => forward v p.1.1 p.2) := by
  apply hv.isLipschitzFieldOn.continuousOn_flowOn.comp_continuous
    (((continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.prodMk continuous_snd))
  intro p
  exact ⟨p.1.property, by norm_num, mem_univ _⟩

/-- Every trajectory is genuinely C¹ on the whole closed physical interval. -/
theorem contDiffOn_forward_time (hv : IsC1FieldOn v Dv 0 1 K) (x : Plane) :
    ContDiffOn ℝ 1 (fun t => forward v t x) (Icc (0 : ℝ) 1) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => forward v s x) (v t (forward v t x)) (Icc (0 : ℝ) 1) t :=
    hv.isLipschitzFieldOn.hasDerivWithinAt_flowOn ht hzero x
  have hvel : ContinuousOn (fun t => v t (forward v t x)) (Icc (0 : ℝ) 1) :=
    hv.continuousOn.comp
      (continuousOn_id.prodMk (hv.isLipschitzFieldOn.continuousOn_flowOn_time hzero x))
      (fun t ht => ⟨ht, mem_univ _⟩)
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  rw [contDiffOn_one_iff_derivWithin huniq]
  refine ⟨fun t ht => (hderiv t ht).differentiableWithinAt, ?_⟩
  exact hvel.congr fun t ht => (hderiv t ht).derivWithin (huniq t ht)

/-- At every physical time, the explicit reverse flow is a pointwise
inverse and is measurable; the forward map preserves actual Lebesgue measure. -/
theorem inverse_at (hv : IsC1FieldOn v Dv 0 1 K)
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, LinearMap.trace ℝ Plane (Dv t x).toLinearMap = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Flow.IsAEMeasurePreservingInverse (forward v t) (inverse v t) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨SmoothFlowMeasure.measurePreserving_flowOn hv htrace ht hzero,
    (SmoothFlowMeasure.measurePreserving_flowOn hv htrace hzero ht).measurable,
    Eventually.of_forall ?_, Eventually.of_forall ?_⟩
  · exact fun x => hv.isLipschitzFieldOn.flowOn_flowOn_self ht hzero x
  · exact fun x => hv.isLipschitzFieldOn.flowOn_flowOn_self hzero ht x

/-- Genuine existence of an invertible regular Lagrangian flow for the
prescribed C¹ divergence-free field. The common set of good labels is the
entire plane, and both inverse identities hold pointwise. -/
theorem isInvertibleRegularLagrangianFlow (hv : IsC1FieldOn v Dv 0 1 K)
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, LinearMap.trace ℝ Plane (Dv t x).toLinearMap = 0) :
    Flow.IsInvertibleRegularLagrangianFlow v (forward v) (inverse v) := by
  refine ⟨(continuous_forward hv).measurable, fun t ht => inverse_at hv htrace ht,
    Eventually.of_forall ?_⟩
  intro x
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hc : ContDiffOn ℝ 1 (fun t => forward v t x) (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using contDiffOn_forward_time hv x
  refine ⟨hc.absolutelyContinuousOnInterval, hv.isLipschitzFieldOn.flowOn_self hzero x, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hv.isLipschitzFieldOn.hasDerivAt_flowOn ⟨ht.1.le, ht.2.le⟩ hzero x

end EulerLean.Euler.SmoothRegularFlow
