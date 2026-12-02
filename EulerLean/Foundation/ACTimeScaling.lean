import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Order.Interval.Set.OrderEmbedding
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Actual positive rescaling of absolutely continuous trajectories

The epsilon-delta definition transfers through the genuine increasing
linear time bijection. Both interval disjointness and total lengths are
proved after scaling. This is a trajectory-calculus prerequisite for
general source intervals, not a rescaled Euler or unit-circulation claim.
-/

namespace EulerLean.ACTimeScaling

open Set Filter
open MeasureTheory
open scoped Topology

theorem precomp_positive_mul {F : Type*} [PseudoMetricSpace F]
    {f : ℝ → F} {T a b : ℝ} (hT : 0 < T)
    (hf : AbsolutelyContinuousOnInterval f (T * a) (T * b)) :
    AbsolutelyContinuousOnInterval (fun t => f (T * t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf ε hε
  refine ⟨δ / T, div_pos hδ hT, ?_⟩
  intro B hB hlen
  let e := OrderIso.mulLeft₀ T hT
  let C : ℕ × (ℕ → ℝ × ℝ) := ⟨B.1, fun i => (e (B.2 i).1, e (B.2 i).2)⟩
  have hC : C ∈ AbsolutelyContinuousOnInterval.disjWithin (T * a) (T * b) := by
    constructor
    · intro i hi
      exact ⟨e.monotone.image_uIcc_subset ⟨_, (hB.1 i hi).1, rfl⟩,
        e.monotone.image_uIcc_subset ⟨_, (hB.1 i hi).2, rfl⟩⟩
    · intro i hi j hj hij
      apply Disjoint.of_preimage e.surjective
      change Disjoint (e.toOrderEmbedding ⁻¹' uIoc (e.toOrderEmbedding (B.2 i).1) (e.toOrderEmbedding (B.2 i).2))
        (e.toOrderEmbedding ⁻¹' uIoc (e.toOrderEmbedding (B.2 j).1) (e.toOrderEmbedding (B.2 j).2))
      rw [OrderEmbedding.preimage_uIoc, OrderEmbedding.preimage_uIoc]
      exact hB.2 hi hj hij
  have hdist (x y : ℝ) : dist (e x) (e y) = T * dist x y := by
    change dist (T * x) (T * y) = _
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hT]
  have hlenC : (∑ i ∈ Finset.range C.1, dist (C.2 i).1 (C.2 i).2) < δ := by
    simp only [C, hdist, ← Finset.mul_sum]
    have hh := (lt_div_iff₀ hT).mp hlen
    nlinarith
  exact hbound C hC hlenC

/-- The entire original trajectory interval is covered by the normalized
parameter. The derivative field must still receive its actual time factor. -/
theorem normalize {F : Type*} [PseudoMetricSpace F] {f : ℝ → F} {T : ℝ}
    (hT : 0 < T) (hf : AbsolutelyContinuousOnInterval f 0 T) :
    AbsolutelyContinuousOnInterval (fun t => f (T * t)) 0 1 := by
  apply precomp_positive_mul hT
  simpa only [mul_zero, mul_one] using hf

/-- Null exceptional time sets pull back through the ACTUAL nonzero
linear time bijection; no differentiability is asserted at endpoints. -/
theorem ae_normalize {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 T)), P s) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), P (T * t) := by
  have hg : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo 0 T → P s :=
    (ae_restrict_iff' measurableSet_Ioo).mp hP
  have hn := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hT.ne').ae hg
  filter_upwards [hn.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with t ht htime
  change T * t ∈ Ioo 0 T → P (T * t) at ht
  apply ht
  exact ⟨mul_pos hT htime.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left htime.2 hT⟩

end EulerLean.ACTimeScaling
