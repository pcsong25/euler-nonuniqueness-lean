import EulerLean.Patch.CanonicalPairExteriorMaterialC1
import EulerLean.Patch.PrescribedExteriorTransport

/-!
# Genuine physical frozen velocities for an actual canonical pair

Source PDF25,30--32. All modeled labels are the actual subtype of P.
Only OTHER members of P become points. Every complementary observed
patch and every other hierarchy index retains its actual canonical field.
Current L1/Top gives original kernel integrability BEFORE the literal
canonical total-minus-pair split. Circulations remain Gamma_n*epsilon;
there is no normalized unit-strength substitution or time derivative.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairSourcePointVelocity
open Set MeasureTheory Euler
open scoped ENNReal

theorem pointVelocity_eq (q L:ℝ) {N n:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (b:Fin 4→ℝ→Plane) (P:Finset (Fin 4))
    (t:ℝ) (i:P)
    (h1:∀k≤N,∀l,MemLp (μ k l t) 1 volume)
    (hTop:∀k≤N,∀l,MemLp (μ k l t) ⊤ volume) :
    let Ω:=fun s=>HierarchyVelocitySplitting.density q L N ε (fun k l=>μ k l s)
    let V:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
    PrescribedExteriorTransport.sourcePointVelocity (fun j:P=>Scales.Gamma q L n*ε j)
      (fun j:P=>b j) V t i =
      FrozenComponentVelocity.physical q L N n ε (fun k l=>μ k l t) (fun l=>b l t) P i :=by
  dsimp only
  have hSplit:=CanonicalPairExteriorMaterialC1.canonical_split q L hnN ε
    (fun k l=>μ k l t) P (b i t) h1 hTop
  have hSum:(∑j∈(Finset.univ.erase i),(Scales.Gamma q L n*ε j) • kernel (b i t-b j t))=
      ∑j∈P.erase (i:Fin 4),(Scales.Gamma q L n*ε j) • kernel (b i t-b j t):=by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),Finset.sum_erase_eq_sub i.property]
    simp only [sub_self,kernel_zero,smul_zero,sub_zero]
    exact Finset.sum_coe_sort P (fun j=>(Scales.Gamma q L n*ε j) • kernel (b i t-b j t))
  change (∑j∈(Finset.univ.erase i),(Scales.Gamma q L n*ε j) • kernel (b i t-b j t))+
    CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n)
      (fun s=>HierarchyVelocitySplitting.density q L N ε (fun k l=>μ k l s)) P t (b i t)=_
  rw [hSum]
  have hField:=hSplit.2.2
  change CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n)
      (fun s=>HierarchyVelocitySplitting.density q L N ε (fun k l=>μ k l s)) P t (b i t)=_ at hField
  rw [hField]
  dsimp only [CanonicalPairCompanionMaterialC1.field,FrozenComponentVelocity.physical,FrozenComponentVelocity.internal]
  abel

end EulerLean.Patch.CanonicalPairSourcePointVelocity
