import EulerLean.Vortex.OutgoingContinuation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Invariance of the actual positive outgoing branch

Source: Proposition 2.2, PDF pages 14–15. On any existing collision-free
isolated trajectory, the initial conditions A=1, V=0, U>0, C>0 propagate
through its entire connected open time interval. Conservation and the linear
saddle equations are derived from the actual complex ODE, rather than assumed
as laws of a reduced trajectory. In particular, A is conserved before using
the coordinate derivatives which require A>0.

The integrating-factor argument uses only mathlib's fundamental theorem of
calculus and derivative-zero constancy. No global orbit or section crossing
is asserted here.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace EulerLean.Vortex.BranchInvariant

/-- The homogeneous scalar equation on an open real interval has its actual
integrating-factor formula, with no sign assumption on the coefficient. -/
theorem eq_initial_mul_exp_integral {s : Set ℝ} {a y : ℝ → ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (ha : ContinuousOn a s)
    (hy : ∀ t ∈ s, HasDerivAt y (a t * y t) t) :
    ∀ t ∈ s, y t = y t₀ * Real.exp (∫ v in t₀..t, a v) := by
  let J : ℝ → ℝ := fun t => ∫ v in t₀..t, a v
  have hJ (t : ℝ) (ht : t ∈ s) : HasDerivAt J (a t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((ha.mono (hsc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (ha.stronglyMeasurableAtFilter hs t ht)
      ((ha t ht).continuousAt (hs.mem_nhds ht))
  have hd (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun v => y v * Real.exp (-J v)) 0 t := by
    apply ((hy t ht).mul (hJ t ht).neg.exp).congr_deriv
    ring
  intro t ht
  have hconst := hs.is_const_of_deriv_eq_zero hsc
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) ht ht₀
  have hvalue : y t * Real.exp (-J t) = y t₀ := by
    simpa only [J, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
      using hconst
  change y t = y t₀ * Real.exp (J t)
  calc
    y t = (y t * Real.exp (-J t)) * Real.exp (J t) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y t₀ * Real.exp (J t) := by rw [hvalue]

open Intrinsic

/-- Actual A conservation has no positivity prerequisite. -/
theorem A_eq_initial {s : Set ℝ} {z w : ℝ → Plane} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hz : ∀ t ∈ s, HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : ∀ t ∈ s, HasDerivAt w (negativeVelocity (z t) (w t)) t) :
    ∀ t ∈ s, A (z t) (w t) = A (z t₀) (w t₀) := by
  have hd (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun v => A (z v) (w v)) 0 t :=
    hasDerivAt_radiusDifference (hz t ht) (hw t ht)
  intro t ht
  exact hs.is_const_of_deriv_eq_zero hsc
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) ht ht₀

/-- Energy conservation also follows from the actual field, before any branch
invariance has been established. -/
theorem E_eq_initial {s : Set ℝ} {z w : ℝ → Plane} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hz : ∀ t ∈ s, HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : ∀ t ∈ s, HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hfree : ∀ t ∈ s, (z t, w t) ∈ collisionFree) :
    ∀ t ∈ s, ActualSaddle.E (z t) (w t) = ActualSaddle.E (z t₀) (w t₀) := by
  have hd (t : ℝ) (ht : t ∈ s) := ActualSaddle.hasDerivAt_E
    (hz t ht) (hw t ht) (hfree t ht).1 (hfree t ht).2.1
    (hfree t ht).2.2.1 (hfree t ht).2.2.2
  intro t ht
  exact hs.is_const_of_deriv_eq_zero hsc
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) ht ht₀

/-- The true saddle coefficient is continuous along any collision-free actual
trajectory; no assumption on the signs of A, U, V, or C is needed. -/
theorem continuousOn_rate {s : Set ℝ} {z w : ℝ → Plane}
    (hz : ∀ t ∈ s, HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : ∀ t ∈ s, HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hfree : ∀ t ∈ s, (z t, w t) ∈ collisionFree) :
    ContinuousOn (fun t => ActualSaddle.rate (z t) (w t)) s := by
  intro t ht
  have hf := hfree t ht
  have hR := (ActualSaddle.hasDerivAt_R (hz t ht) (hw t ht)
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).continuousAt
  have hA := (hasDerivAt_radiusDifference (hz t ht) (hw t ht)).continuousAt
  have hS : ContinuousAt (fun v => S (z v) (w v)) t :=
    (Complex.continuous_normSq.continuousAt.comp (hz t ht).continuousAt).add
      (Complex.continuous_normSq.continuousAt.comp (hw t ht).continuousAt)
  have hC := (Intrinsic.hasDerivAt_C (hz t ht) (hw t ht)
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).continuousAt
  have hD := (ActualSaddle.hasDerivAt_Delta (hz t ht) (hw t ht)
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).continuousAt
  exact (((continuousAt_const.mul (hR.add hA)).mul hS).mul hC).div
    ((hR.pow 2).mul hD)
    (mul_ne_zero (pow_ne_zero 2 (ne_of_gt (R_pos hf.1 hf.2.1)))
      (ne_of_gt (Delta_pos hf.2.2.1 hf.2.2.2))) |>.continuousWithinAt

/-- The positive outgoing branch is invariant on every connected open time
domain of an existing collision-free isolated trajectory. Only the four
initial branch conditions are hypotheses. -/
theorem positive_branch {s : Set ℝ} {z w : ℝ → Plane} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hz : ∀ t ∈ s, HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : ∀ t ∈ s, HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hfree : ∀ t ∈ s, (z t, w t) ∈ collisionFree)
    (hA₀ : A (z t₀) (w t₀) = 1) (hV₀ : ActualSaddle.V (z t₀) (w t₀) = 0)
    (hU₀ : 0 < ActualSaddle.U (z t₀) (w t₀)) (hC₀ : 0 < C (z t₀) (w t₀)) :
    ∀ t ∈ s, A (z t) (w t) = 1 ∧ ActualSaddle.V (z t) (w t) = 0 ∧
      0 < ActualSaddle.U (z t) (w t) ∧ 1 < R (z t) (w t) ∧
        0 < C (z t) (w t) ∧ ActualSaddle.E (z t) (w t) = 2 := by
  have hA (t : ℝ) (ht : t ∈ s) : A (z t) (w t) = 1 :=
    (A_eq_initial hs hsc ht₀ hz hw t ht).trans hA₀
  have hrate := continuousOn_rate hz hw hfree
  have hU := eq_initial_mul_exp_integral hs hsc ht₀ hrate
    (fun t ht => ActualSaddle.hasDerivAt_U (hz t ht) (hw t ht)
      (hfree t ht).1 (hfree t ht).2.1 (hfree t ht).2.2.1 (hfree t ht).2.2.2
      (by rw [hA t ht]; norm_num))
  have hV := eq_initial_mul_exp_integral hs hsc ht₀ hrate.neg
    (fun t ht => ActualSaddle.hasDerivAt_V (hz t ht) (hw t ht)
      (hfree t ht).1 (hfree t ht).2.1 (hfree t ht).2.2.1 (hfree t ht).2.2.2
      (by rw [hA t ht]; norm_num))
  have hVzero (t : ℝ) (ht : t ∈ s) : ActualSaddle.V (z t) (w t) = 0 := by
    simpa only [hV₀, zero_mul] using hV t ht
  have hUpos (t : ℝ) (ht : t ∈ s) : 0 < ActualSaddle.U (z t) (w t) := by
    rw [hU t ht]
    exact mul_pos hU₀ (Real.exp_pos _)
  have hRgt (t : ℝ) (ht : t ∈ s) : 1 < R (z t) (w t) :=
    Outgoing.one_lt_R (hfree t ht).1 (hfree t ht).2.1
      (hA t ht) (hVzero t ht) (hUpos t ht)
  have hCne (t : ℝ) (ht : t ∈ s) : C (z t) (w t) ≠ 0 := by
    have hc := Outgoing.C_sq_eq (hfree t ht).1 (hfree t ht).2.1
      (hA t ht) (hVzero t ht)
    have hr := hRgt t ht
    intro heq
    rw [heq] at hc
    nlinarith
  have hCcont : ContinuousOn (fun t => C (z t) (w t)) s := by
    intro t ht
    exact (Intrinsic.hasDerivAt_C (hz t ht) (hw t ht)
      (hfree t ht).1 (hfree t ht).2.1 (hfree t ht).2.2.1
      (hfree t ht).2.2.2).continuousAt.continuousWithinAt
  have hCpos (t : ℝ) (ht : t ∈ s) : 0 < C (z t) (w t) := by
    by_contra hn
    have hcle := le_of_not_gt hn
    obtain ⟨v, hv, heq⟩ := hsc.intermediate_value₂ ht ht₀ hCcont continuousOn_const
      hcle hC₀.le
    exact hCne v hv heq
  intro t ht
  exact ⟨hA t ht, hVzero t ht, hUpos t ht, hRgt t ht, hCpos t ht,
    Outgoing.energy_eq_two (hfree t ht).1 (hfree t ht).2.1 (hA t ht) (hVzero t ht)⟩

/-- The same invariance statement for the actual paired state-space ODE. -/
theorem positive_branch_state {s : Set ℝ} {u : ℝ → VortexState} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hu : ∀ t ∈ s, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ s, u t ∈ collisionFree)
    (hA₀ : A (u t₀).1 (u t₀).2 = 1) (hV₀ : ActualSaddle.V (u t₀).1 (u t₀).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u t₀).1 (u t₀).2)
    (hC₀ : 0 < C (u t₀).1 (u t₀).2) :
    ∀ t ∈ s, A (u t).1 (u t).2 = 1 ∧ ActualSaddle.V (u t).1 (u t).2 = 0 ∧
      0 < ActualSaddle.U (u t).1 (u t).2 ∧ 1 < R (u t).1 (u t).2 ∧
        0 < C (u t).1 (u t).2 ∧ ActualSaddle.E (u t).1 (u t).2 = 2 := by
  have hz (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun v => (u v).1) (positiveVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using
      (hu t ht).hasFDerivAt.fst.hasDerivAt
  have hw (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun v => (u v).2) (negativeVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using
      (hu t ht).hasFDerivAt.snd.hasDerivAt
  exact positive_branch hs hsc ht₀ hz hw hfree hA₀ hV₀ hU₀ hC₀

/-- Initial branch data alone give an extension past every finite right
endpoint of an existing collision-free solution. The extended solution is
proved to remain on the same branch as well. This is an extension theorem,
not the construction of a maximal or global trajectory. -/
theorem exists_right_extension {u : ℝ → VortexState} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioo a b, u t ∈ collisionFree)
    (hA₀ : A (u t₀).1 (u t₀).2 = 1) (hV₀ : ActualSaddle.V (u t₀).1 (u t₀).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u t₀).1 (u t₀).2)
    (hC₀ : 0 < C (u t₀).1 (u t₀).2) :
    ∃ c > b, ∃ v : ℝ → VortexState,
      (∀ t ∈ Ioo a b, v t = u t) ∧
        ∀ t ∈ Ioo a c, v t ∈ collisionFree ∧ HasDerivAt v (isolatedField (v t)) t ∧
          A (v t).1 (v t).2 = 1 ∧ ActualSaddle.V (v t).1 (v t).2 = 0 ∧
            0 < ActualSaddle.U (v t).1 (v t).2 ∧ 1 < R (v t).1 (v t).2 ∧
              0 < C (v t).1 (v t).2 ∧ ActualSaddle.E (v t).1 (v t).2 = 2 := by
  have hb := positive_branch_state isOpen_Ioo isPreconnected_Ioo ht₀ hu hfree hA₀ hV₀ hU₀ hC₀
  obtain ⟨c, hcb, v, hagree, hv⟩ :=
    OutgoingContinuation.exists_right_extension_on_positive_branch (ht₀.1.trans ht₀.2) hu
      (fun t ht => ⟨hfree t ht, (hb t ht).1, (hb t ht).2.1, (hb t ht).2.2.1⟩)
  have ht₀' : t₀ ∈ Ioo a c := ⟨ht₀.1, ht₀.2.trans hcb⟩
  have hbase : v t₀ = u t₀ := hagree t₀ ht₀
  have hb' := positive_branch_state isOpen_Ioo isPreconnected_Ioo ht₀'
    (fun t ht => (hv t ht).2) (fun t ht => (hv t ht).1)
    (by simpa only [hbase] using hA₀) (by simpa only [hbase] using hV₀)
    (by simpa only [hbase] using hU₀) (by simpa only [hbase] using hC₀)
  exact ⟨c, hcb, v, hagree, fun t ht => ⟨(hv t ht).1, (hv t ht).2, hb' t ht⟩⟩

end EulerLean.Vortex.BranchInvariant
