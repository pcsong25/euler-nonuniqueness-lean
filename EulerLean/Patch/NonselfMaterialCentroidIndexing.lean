import EulerLean.Patch.NonselfMaterialCentroidAlgebra
import EulerLean.Patch.NonselfMaterialAllDerivatives

/-!
# The literal finite nonself source index set

Only the observed pair (n,i) is erased from the inclusive finite product.
Kernel-checked finite sum identities retain every remote configuration
and all three companions. They identify both the actual signed canonical
nonself velocity and the ORIGINAL frozen material-integral field with
the same finite source set. No PDE or analytic premise occurs here.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialCentroidIndexing
open Set MeasureTheory Euler

def indices (N n:ℕ) (i:Fin 4):Finset (ℕ×Fin 4):=
  ((Finset.range (N+1))×ˢ(Finset.univ:Finset (Fin 4))).erase (n,i)

theorem mem_indices {N n:ℕ} {i:Fin 4} {p:ℕ×Fin 4}:
    p∈indices N n i↔p.1≤N ∧ (p.1≠n∨p.2≠i):=by
  rcases p with ⟨k,l⟩
  simp only [indices,Finset.mem_erase,Finset.mem_product,Finset.mem_range,Finset.mem_univ,
    and_true,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hne,hk⟩
    refine ⟨hk,?_⟩
    by_cases hkn:k=n
    · right
      intro hli
      exact hne (Prod.ext hkn hli)
    · exact Or.inl hkn
  · rintro ⟨hk,hne⟩
    refine ⟨?_,hk⟩
    intro he
    rcases hne with hkn|hli
    · exact hkn (congrArg Prod.fst he)
    · exact hli (congrArg Prod.snd he)

theorem sum_indices {E:Type*} [AddCommGroup E] {n N:ℕ} (hnN:n≤N) (i:Fin 4)
    (f:ℕ→Fin 4→E):
    (∑p∈indices N n i,f p.1 p.2)=
      (∑k∈(Finset.range (N+1)).erase n,∑l:Fin 4,f k l)+∑l∈Finset.univ.erase i,f n l:=by
  have hn:n∈Finset.range (N+1):=Finset.mem_range.mpr (Nat.lt_succ_of_le hnN)
  have hp:(n,i)∈(Finset.range (N+1))×ˢ(Finset.univ:Finset (Fin 4)):=by simp only [Finset.mem_product,hn,Finset.mem_univ,and_self]
  apply add_right_cancel (b:=f n i)
  calc
    _=∑p∈(Finset.range (N+1))×ˢ(Finset.univ:Finset (Fin 4)),f p.1 p.2:=
      Finset.sum_erase_add _ _ hp
    _=∑k∈Finset.range (N+1),∑l:Fin 4,f k l:=Finset.sum_product _ _ _
    _=(∑k∈(Finset.range (N+1)).erase n,∑l:Fin 4,f k l)+(∑l:Fin 4,f n l):=
      (Finset.sum_erase_add _ _ hn).symm
    _=_:=by rw [←Finset.sum_erase_add (Finset.univ:Finset (Fin 4)) (f n) (Finset.mem_univ i)];abel

theorem velocity_eq (q L:ℝ) {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (i:Fin 4):
    NonselfMaterialCentroidAlgebra.velocity (indices N n i) (fun p=>Scales.Gamma q L p.1*ε p.2)
      (fun p=>μ p.1 p.2)=HierarchyVelocitySplitting.nonself q L N n i ε μ:=by
  funext x
  dsimp only [NonselfMaterialCentroidAlgebra.velocity]
  rw [sum_indices hnN i (fun k l=>(Scales.Gamma q L k*ε l) • canonicalVelocity (μ k l) x)]
  rfl

theorem frozen_field_eq (q L:ℝ) {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (b:Fin 4→Plane) (i:Fin 4):
    NonselfMaterialCentroidAlgebra.field (indices N n i) (fun p=>Scales.Gamma q L p.1*ε p.2)
      (fun p=>μ p.1 p.2) (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))=
      NonselfMaterialAllDerivatives.field q L N n ε μ b i:=by
  funext x
  dsimp only [NonselfMaterialCentroidAlgebra.field]
  rw [sum_indices hnN i (fun k l=>ExteriorMaterialAnalytic.field
    (fun y=>(Scales.Gamma q L k*ε l)*μ k l y)
    (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
    (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ)) x)]
  rfl

end EulerLean.Patch.NonselfMaterialCentroidIndexing
