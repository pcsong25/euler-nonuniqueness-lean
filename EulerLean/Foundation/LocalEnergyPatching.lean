/-
Local-to-global gluing for a continuous scalar energy primitive.
PRIMARY continuous induction propagates the closed sublevel set from
any chosen initial time. Only genuine local RIGHT comparisons are needed;
no endpoint derivative, global differentiability or global energy law is
assumed. Applications must derive the local comparisons from their actual
PDE on overlapping charts. This is the elementary patching step used in
source PDF86--87 analytic continuation, not a PDE/continuation theorem.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace EulerLean.Foundation.LocalEnergyPatching
open Set Filter
open scoped Topology

theorem antitoneOn_of_local_right {a b:ℝ} {f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc a b))
    (hLocal:∀t∈Ico a b,∃δ>0,∀s∈Icc t (min b (t+δ)),f s≤f t):
    AntitoneOn f (Icc a b):=by
  intro x hx y hy hxy
  let S:Set ℝ:={t|f t≤f x}
  have hclosed:IsClosed (S∩Icc x y):=by
    have hh:ContinuousOn f (Icc x y):=hf.mono (Icc_subset_Icc hx.1 hy.2)
    have he:S∩Icc x y=Icc x y∩f ⁻¹' Iic (f x):=by
      ext t
      exact and_comm
    rw [he]
    exact hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAll:Icc x y⊆S:=hclosed.Icc_subset_of_forall_mem_nhdsWithin (show x∈S from (le_rfl : f x≤f x)) (by
    intro t ht
    obtain ⟨δ,hδ,hd⟩:=hLocal t ⟨hx.1.trans ht.2.1,ht.2.2.trans_le hy.2⟩
    apply mem_nhdsWithin.mpr
    refine ⟨Iio (min b (t+δ)),isOpen_Iio,lt_min (ht.2.2.trans_le hy.2) (by linarith),?_⟩
    intro s hs
    exact (hd s ⟨hs.2.le,hs.1.le⟩).trans ht.1)
  exact hAll ⟨hxy,le_rfl⟩

end EulerLean.Foundation.LocalEnergyPatching
