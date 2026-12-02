import EulerLean.Imported.LeanPDE.SmoothVariation
import EulerLean.Euler.SmoothMeasurePreserving

/-!
# Measure preservation of the constructed smooth planar flow

For a genuinely C¹ prescribed planar field with bounded spatial derivative
on a finite time slab, the actual constructed flow has a spatial derivative
given by its proved variational equation. Trace zero preserves its real
determinant in either time direction, and genuine change of variables proves
Lebesgue measure preservation. No Jacobian or measure-preservation hypothesis
on the flow is assumed.
-/

noncomputable section

namespace EulerLean.Euler.SmoothFlowMeasure

open Set MeasureTheory PDE.Analysis.ODE
open scoped NNReal

variable {v : ℝ → Plane → Plane} {Dv : ℝ → Plane → Plane →L[ℝ] Plane}
  {a b : ℝ} {K : ℝ≥0}

/-- The actual flow is bijective, with its inverse given by the flow in the
opposite time direction. This uses the proved ODE uniqueness/cocycle law. -/
theorem bijective_flowOn (hv : IsC1FieldOn v Dv a b K)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Function.Bijective (flowOn v a b s t) := by
  have hleft : Function.LeftInverse (flowOn v a b t s) (flowOn v a b s t) :=
    fun x => hv.isLipschitzFieldOn.flowOn_flowOn_self hs ht x
  have hright : Function.RightInverse (flowOn v a b t s) (flowOn v a b s t) :=
    fun x => hv.isLipschitzFieldOn.flowOn_flowOn_self ht hs x
  exact ⟨hleft.injective, hright.surjective⟩

/-- The determinant is one for every pair of times in the slab. For a final
time preceding the initial time, equality of the two endpoint determinants
is used in reverse; no determinant of an inverse is assumed. -/
theorem det_variationOn_eq_one (hv : IsC1FieldOn v Dv a b K)
    (htrace : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Plane (Dv r x).toLinearMap = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Plane) :
    LinearMap.det (variationOn v Dv a b s t x).toLinearMap = 1 := by
  rcases le_total t s with hts | hst
  · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
    exact JacobianArea.det_eq_one_of_variational hts
      (fun r hr => hv.hasDerivAt_variationOn (hsub hr) ht x)
      (fun r hr => htrace r (hsub hr) _) (hv.variationOn_self ht x)
  · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have heq := JacobianArea.det_eq_initial_of_trace_zero hst
      (fun r hr => hv.hasDerivAt_variationOn (hsub hr) ht x)
      (fun r hr => htrace r (hsub hr) _)
    rw [hv.variationOn_self ht x] at heq
    simpa only [ContinuousLinearMap.coe_id, LinearMap.det_id] using heq.symm

/-- The actual smooth divergence-free flow preserves planar Lebesgue
measure for every pair of times, including the reverse-time flow. -/
theorem measurePreserving_flowOn (hv : IsC1FieldOn v Dv a b K)
    (htrace : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Plane (Dv r x).toLinearMap = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    MeasurePreserving (flowOn v a b s t) volume volume := by
  exact SmoothMeasurePreserving.measurePreserving_of_bijective_det_one
    (hv.hasFDerivAt_flowOn hs ht) (bijective_flowOn hv hs ht)
    (det_variationOn_eq_one hv htrace hs ht)

end EulerLean.Euler.SmoothFlowMeasure
