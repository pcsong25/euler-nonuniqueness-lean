import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.NNReal.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A common right-slope bound for the literal finite positive maximum

Source printed52. The maximum uses the SAME NNReal finite supremum as
the actual lower-error maximum. Finite eventual intersection and order
algebra suffice, including the empty label set. There is no continuity,
active-label selection, derivative or actual PDE comparison assumption.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.FinitePositiveMaximumDini
open Set Filter
open scoped Topology

theorem common_bound {ι:Type*} [Fintype ι] (f:ι→ℝ→ℝ) (t R:ℝ) (hR:0≤R)
    (hRow:∀i:ι,∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,(f i (t+h)-f i t)/h≤R+ε):
    let M:=fun u:ℝ=>((Finset.univ.sup (fun i:ι=>Real.toNNReal (f i u)):NNReal):ℝ)
    ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,(M (t+h)-M t)/h≤R+ε:=by
  classical
  dsimp only
  let M:=fun u:ℝ=>((Finset.univ.sup (fun i:ι=>Real.toNNReal (f i u)):NNReal):ℝ)
  intro ε hε
  have hAll:∀ᶠh:ℝ in 𝓝[>] 0,∀i:ι,(f i (t+h)-f i t)/h≤R+ε:=
    Filter.eventually_all.mpr (fun i=>hRow i ε hε)
  filter_upwards [hAll,self_mem_nhdsWithin] with h hh hp
  change 0<h at hp
  change (M (t+h)-M t)/h≤R+ε
  let B:=M t+(R+ε)*h
  have hM:0≤M t:=NNReal.coe_nonneg _
  have hB:0≤B:=add_nonneg hM (mul_nonneg (add_nonneg hR hε.le) hp.le)
  have hCurrent (i:ι):f i t≤M t:=
    (Real.le_coe_toNNReal (f i t)).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f:=fun j:ι=>Real.toNNReal (f j t)) (Finset.mem_univ i)))
  have hFuture (i:ι):f i (t+h)≤B:=by
    have hs: f i (t+h)-f i t≤(R+ε)*h:=(div_le_iff₀ hp).mp (hh i)
    calc
      _≤(R+ε)*h+f i t:=(sub_le_iff_le_add).mp hs
      _≤(R+ε)*h+M t:=add_le_add le_rfl (hCurrent i)
      _=B:=add_comm _ _
  have hSup:(Finset.univ.sup (fun i:ι=>Real.toNNReal (f i (t+h))):NNReal)≤Real.toNNReal B:=
    Finset.sup_le (fun i _=>Real.toNNReal_mono (hFuture i))
  have hMax:M (t+h)≤B:=by
    have hc:=NNReal.coe_le_coe.mpr hSup
    simpa only [Real.coe_toNNReal _ hB] using hc
  exact (div_le_iff₀ hp).mpr ((sub_le_iff_le_add).mpr (hMax.trans_eq (add_comm _ _)))

end EulerLean.FinitePositiveMaximumDini
