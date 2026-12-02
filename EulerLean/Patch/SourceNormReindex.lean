import EulerLean.Patch.SourceExteriorNormIdentification

/-!
# Exact reindexing of actual finite source norms

PDF24--25. A fixed finite label equivalence preserves the literal full
receiving union, actual erased-sum point velocities and EXTENDED material
maximum. Real norm conversion retains both finite raw norms explicitly.
No field, derivative, norm cap, geometry or PDE certificate is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNormReindex
open Set MeasureTheory MaterialStreamHessian
open scoped ENNReal
section Labels
variable {ι κ:Type*}

theorem neighborhood_reindex (e:ι≃κ) (r:ℝ) (b:κ→ℝ→Plane) (t:ℝ):
    SourceExteriorNormIdentification.neighborhood r (b∘e) t=
      SourceExteriorNormIdentification.neighborhood r b t:=by
  ext x
  simp only [SourceExteriorNormIdentification.neighborhood,mem_iUnion,Function.comp_apply]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩:=e.surjective j
    exact ⟨i,hj⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem point_velocity_reindex (e:ι≃κ) (ε:κ→ℝ) (b:κ→ℝ→Plane)
    (V:ℝ→Plane→Plane) (t:ℝ) (i:ι):
    PrescribedExteriorTransport.sourcePointVelocity (ε∘e) (b∘e) V t i=
      PrescribedExteriorTransport.sourcePointVelocity ε b V t (e i):=by
  simp only [PrescribedExteriorTransport.sourcePointVelocity,Function.comp_apply]
  congr 1
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Finset.sum_erase_eq_sub (Finset.mem_univ (e i))]
  simp only [sub_self,kernel_zero,smul_zero,sub_zero]
  exact e.sum_comp (fun j=>ε j • kernel (b (e i) t-b j t))

/-- The literal extended maximum, before any real conversion. -/
def materialRaw (r:ℝ) (ε:ι→ℝ) (b:ι→ℝ→Plane) (V:ℝ→Plane→Plane) (t:ℝ):ℝ≥0∞:=
  Finset.univ.sup (fun i=>eLpNorm (fun x=>materialJacobian (Function.uncurry V)
    (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)) ⊤
    ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)))

theorem materialRaw_reindex (e:ι≃κ) (r:ℝ) (ε:κ→ℝ) (b:κ→ℝ→Plane)
    (V:ℝ→Plane→Plane) (t:ℝ):
    materialRaw r (ε∘e) (b∘e) V t=materialRaw r ε b V t:=by
  unfold materialRaw
  simp_rw [neighborhood_reindex e r b t,point_velocity_reindex e ε b V t]
  let f:κ→ℝ≥0∞:=fun j=>eLpNorm (fun x=>materialJacobian (Function.uncurry V)
    (PrescribedExteriorTransport.sourcePointVelocity ε b V t j) (t,x)) ⊤
    ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t))
  change Finset.univ.sup (fun i:ι=>f (e i))=Finset.univ.sup f
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact Finset.le_sup (f:=f) (Finset.mem_univ (e i))
  · apply Finset.sup_le
    intro j _
    obtain ⟨i,rfl⟩:=e.surjective j
    exact Finset.le_sup (f:=fun i:ι=>f (e i)) (Finset.mem_univ i)

/-- Both actual raw finiteness facts precede the literal real identity. -/
theorem materialNorm_reindex (e:ι≃κ) (r:ℝ) (ε:κ→ℝ) (b:κ→ℝ→Plane)
    (V:ℝ→Plane→Plane) (t:ℝ) (hFinite:materialRaw r ε b V t<⊤):
    materialRaw r (ε∘e) (b∘e) V t<⊤ ∧ materialRaw r ε b V t<⊤ ∧
      SourceExteriorNormIdentification.materialNorm r (ε∘e) (b∘e) V t=
        SourceExteriorNormIdentification.materialNorm r ε b V t:=by
  have hRaw:=materialRaw_reindex e r ε b V t
  refine ⟨hRaw.trans_lt hFinite,hFinite,?_⟩
  change (materialRaw r (ε∘e) (b∘e) V t).toReal=(materialRaw r ε b V t).toReal
  exact congrArg ENNReal.toReal hRaw

end Labels

/-- Fixed original labels0 and2; signs and strengths are not changed. -/
def firstPairEquiv:Fin 2≃({0,2}:Finset (Fin 4)) where
  toFun i:=if i=0 then ⟨0,by simp⟩ else ⟨2,by simp⟩
  invFun j:=if (j:Fin 4)=0 then 0 else 1
  left_inv:=Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
  right_inv j:=by
    rcases j with ⟨j,hj⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;>rfl

/-- Fixed original labels1 and3; signs and strengths are not changed. -/
def secondPairEquiv:Fin 2≃({1,3}:Finset (Fin 4)) where
  toFun i:=if i=0 then ⟨1,by simp⟩ else ⟨3,by simp⟩
  invFun j:=if (j:Fin 4)=1 then 0 else 1
  left_inv:=Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
  right_inv j:=by
    rcases j with ⟨j,hj⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;>rfl

@[simp] theorem firstPair_zero:((firstPairEquiv 0):Fin 4)=0:=rfl
@[simp] theorem firstPair_one:((firstPairEquiv 1):Fin 4)=2:=rfl
@[simp] theorem secondPair_zero:((secondPairEquiv 0):Fin 4)=1:=rfl
@[simp] theorem secondPair_one:((secondPairEquiv 1):Fin 4)=3:=rfl

end EulerLean.Patch.SourceNormReindex
