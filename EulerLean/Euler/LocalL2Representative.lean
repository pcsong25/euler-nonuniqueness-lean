import EulerLean.Euler.RepresentedClosedTimeLimit

/-!
# A genuine joint representative of the SAME local L2 path at EVERY time

Source PDF65–67, representative handling in the selected-limit argument.
The actual continuous quotient classes of one given velocity on all integer
balls are compatible by the primary restriction identity. The audited local
joint-representative construction therefore supplies ONE strongly measurable
function. Countably many balls prove section agreement at EACH closed time,
including both endpoints; no spacetime-only agreement is substituted for it.
Continuous clamping extends the representative to all real times without
selecting a subsequence or changing any physical local L2 class.

No joint regularity of arbitrary chosen Lp coercions, strong measurability of
the original velocity, pointwise continuity or flow/PDE condition is assumed.
The output has time-dependent spatial null sets. Actual trajectory and weak
Euler transfers require the separate genuine spacetime-AE congruence lemmas.
-/

noncomputable section
namespace EulerLean.Euler.LocalL2Representative
open Set Filter MeasureTheory Metric CanonicalLocalTimeCompactness
open scoped ENNReal Topology

theorem exists_stronglyMeasurable {U:ℝ→Plane→Plane} (hU:StrongLocalL2Path U) :
    ∃v:ℝ→Plane→Plane,StronglyMeasurable (Function.uncurry v) ∧
      ∀t,t∈Icc (0:ℝ) 1 → U t=ᵐ[volume]v t := by
  let z (k:ℕ) (t:Time):Lp Plane 2 (LocalLpJointRepresentative.ballMeasure k):=
    ((hU ((k:ℝ)+1) (by positivity)).memLp t t.2).toLp (U t)
  have hc (k:ℕ):Continuous (z k):=(hU ((k:ℝ)+1) (by positivity)).continuous
  have hcompat (j k:ℕ) (hjk:j≤k) (t:Time):
      LocalLpRestriction.ball (show (j:ℝ)+1≤(k:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hjk 1)
        (z k t)=z j t:=by
    exact LocalLpRestriction.restrict_toLp _ ((hU ((k:ℝ)+1) (by positivity)).memLp t t.2)
  obtain ⟨V,hVm,hVe⟩:=LocalLpJointRepresentative.exists_joint_representative z
    (fun k↦(hc k).stronglyMeasurable) hcompat
  let v:=RepresentedClosedTimeLimit.extend V
  refine ⟨v,RepresentedClosedTimeLimit.stronglyMeasurable_extend hVm,?_⟩
  intro t ht
  have hlocal (k:ℕ):∀ᵐ x ∂volume,x∈Metric.ball (0:Plane) ((k:ℝ)+1) → v t x=U t x:=by
    apply (ae_restrict_iff' measurableSet_ball).mp
    have he:=(hVe k ⟨t,ht⟩).trans (((hU ((k:ℝ)+1) (by positivity)).memLp t ht).coeFn_toLp)
    filter_upwards [he] with x hx
    change V (projIcc 0 1 zero_le_one t,x)=U t x
    rw [projIcc_of_mem zero_le_one ht]
    exact hx
  filter_upwards [ae_all_iff.mpr hlocal] with x hx
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
  exact (hx k (mem_ball_zero_iff.mpr (by linarith))).symm

end EulerLean.Euler.LocalL2Representative
