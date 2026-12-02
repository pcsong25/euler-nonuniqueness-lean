import EulerLean.Foundation.Plane
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact finite endpoint decomposition of the two source means

Source printed50, (5.16). The matrix entries are arbitrary actual planar
values. Split the original inclusive cutoff into the lower indices,
its two distinguished endpoints and the strictly upper tail. This is
finite algebra only; no PDE, time jet, crossing or envelope is supplied.
-/
set_option autoImplicit false
namespace EulerLean.Patch.HierarchyMeanEndpointAlgebra

/-- Literal signs and inclusive cutoff in the manuscript endpoint identity. -/
theorem endpoint_split (C:ℕ→ℕ→Plane) {k n N:ℕ} (hkn:k<n) (hnN:n≤N):
    (∑j∈Finset.range (N+1),(C k j-C n j))=
      C k k-C n n+(∑j∈(Finset.range n).erase k,(C k j-C n j))-C n k+C k n+
        ∑j∈Finset.Ico (n+1) (N+1),(C k j-C n j):=by
  let f:=fun j=>C k j-C n j
  have hk:k∈Finset.range n:=Finset.mem_range.mpr hkn
  change (∑j∈Finset.range (N+1),f j)=_
  rw [←Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ hnN),Finset.sum_range_succ,
    ←Finset.sum_erase_add (Finset.range n) f hk]
  dsimp only [f]
  simp only [sub_eq_add_neg]
  ac_rfl

end EulerLean.Patch.HierarchyMeanEndpointAlgebra
