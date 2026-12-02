import EulerLean.Patch.OriginalFixedEulerObservable
import EulerLean.Patch.CofinalFiniteInstability

/-! One fixed-scale family, one subsequence and the original signed
disk datum. This assembles every hypothesis of Proposition 6.1 from
the actual Euler pairs of the cascade. The center limits are retained
for both branches and all disks of the common datum. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalCommonEulerLimit
open Set Filter MeasureTheory Euler Vortex Scales Compactness
open OriginalAmplificationState OriginalFiniteFamilyData HierarchyQuietSelectedTriggeredInitializationC1
open scoped ENNReal Topology

theorem exists_family {q:ℝ} (hq:3≤q) :
    ∃s:Settings,s.q=q ∧ 0<s.L ∧ OriginalDonorScaleChoice.Admissible s.q s.rn s.ap s.δ ∧
    (∃η:ℝ,QuietNumericalData s.q s.L s.B 1 s.δ s.rn η (2*s.C) ∅) ∧
    ∃hq₀:1<s.q,∃f:∀r:ℕ,FiniteFamily s (r+1) hq₀,∃ψ T:ℕ→ℝ,∃σ:ℕ→ℕ,StrictMono σ ∧
    ∃b:ℕ→Fin 4→Plane,
    (∀κ j i,Tendsto (fun n=>paddedCenters (f (σ n)) (ψ (σ n)) κ j i) atTop (𝓝 (b j i))) ∧
    HasCompactSupport (SignedHierarchyData.datum s.q s.L b) ∧ ∃φ:Plane→ℝ,∃t₀:ℝ,
    FiniteInstabilityHypotheses s.q hq₀ (fun κ n=>initialDatum (f (σ n)) (ψ (σ n)) κ)
      (fun κ n=>evolution (f (σ n)) (ψ (σ n)) κ) (SignedHierarchyData.datum s.q s.L b) φ t₀
      (Gamma s.q s.L 0) (fun n=>T (σ n)) :=by
  obtain ⟨s,hsq,hL,hδ,⟨η,hNum⟩,hq₀,f,ψ,T,t₀,ht₀,φ,hφ,hComp,σ,hσ,hObs⟩:=OriginalFixedEulerObservable.exists_family hq
  have hqs:3≤s.q:=hsq.symm ▸ hq
  have hN:=hNum
  obtain ⟨_,_,_,_,_,_,_,_,_,hWidth,_⟩:=hN
  let data:=fun κ n=>initialDatum (f n) (ψ n) κ
  let e:=fun κ n=>evolution (f n) (ψ n) κ
  let c:=fun κ n=>paddedCenters (f n) (ψ n) κ
  have hRep (κ:Branch)(n:ℕ):data κ n=SignedHierarchyData.finiteDatum s.q s.L (n+2) (c κ n):=
    datum_eq_finiteDatum (f n) (ψ n) κ
  have hb (κ:Branch)(n j:ℕ)(i:Fin 4):‖c κ n j i‖≤centerBound (s.u 0):=
    centers_bound (f n) hqs hL.le (fun k=>(hWidth k).le) (ψ n) κ j i
  have heq (n j:ℕ)(hj:j<n+1)(i:Fin 4):c .trig n j i=c .quiet n j i:=
    congrFun (centers_eq_below (f n) (ψ n) j hj) i
  obtain ⟨ρ,hρ,b,hC,hcompact,hFinite⟩:=CofinalFiniteInstability.on_observed hqs hL e c hRep hb heq
    hφ hComp ht₀ (Gamma_pos s.q s.L 0) T σ hσ hObs
  exact ⟨s,hsq,hL,hδ,⟨η,hNum⟩,hq₀,f,ψ,T,σ∘ρ,hσ.comp hρ,b,hC,hcompact,φ,t₀,hFinite⟩

end EulerLean.Patch.OriginalCommonEulerLimit
