import EulerLean.Patch.CofinalOriginalObservableSelection
import EulerLean.Patch.OriginalFiniteFamilyPartition
import EulerLean.Patch.OriginalFiniteDiskNorms

/-! Proposition 6.10 on the original finite Euler solutions. The
coarsest disk centers agree within each pair. Both families keep the
same scale, test, positive lower time and signed circulation gap. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFixedEulerObservable
open Set Filter MeasureTheory Euler Vortex Scales Compactness
open OriginalAmplificationState OriginalFiniteFamilyData OriginalFiniteFamilyPartition
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped ENNReal Topology

theorem exists_family {q:ℝ} (hq:3≤q) :
    ∃s:Settings,s.q=q ∧ 0<s.L ∧ OriginalDonorScaleChoice.Admissible s.q s.rn s.ap s.δ ∧
    (∃η:ℝ,QuietNumericalData s.q s.L s.B 1 s.δ s.rn η (2*s.C) ∅) ∧
    ∃hq₀:1<s.q,∃f:∀r:ℕ,FiniteFamily s (r+1) hq₀,∃ψ T:ℕ→ℝ,
    ∃t₀>0,∃φ:Plane→ℝ,ContDiff ℝ (⊤:ℕ∞) φ ∧ HasCompactSupport φ ∧
    ∃σ:ℕ→ℕ,StrictMono σ ∧ ∀n,T (σ n)∈Icc t₀ (1/4) ∧
      Integrable (fun x=>φ x*((evolution (f (σ n)) (ψ (σ n)) .trig).vorticity (T (σ n)) x-
        (evolution (f (σ n)) (ψ (σ n)) .quiet).vorticity (T (σ n)) x)) volume ∧
      Gamma s.q s.L 0≤∫x,φ x*((evolution (f (σ n)) (ψ (σ n)) .trig).vorticity (T (σ n)) x-
        (evolution (f (σ n)) (ψ (σ n)) .quiet).vorticity (T (σ n)) x) :=by
  obtain ⟨Cgap,hgap,hObserve⟩:=SourceFixedObservable.exists_constant_varying
  obtain ⟨s,hsq,hL,hh,hδ,hNum,hq₀,f,ψ,T,hGeom⟩:=
    CofinalOriginalObservableSelection.exists_family hq Cgap hgap
  have hqs:3≤s.q:=hsq.symm ▸ hq
  let data:=fun κ n=>initialDatum (f n) (ψ n) κ
  let e:=fun κ n=>evolution (f n) (ψ n) κ
  let μ:=fun κ n=>(f n).tags (ψ n) (branchMode κ) 0
  let centers₀:=fun n=>paddedCenters (f n) (ψ n) .quiet 0
  let ζ:=fun κ n k=>level (f n) (ψ n) κ k (T n)
  have hRep (κ:Branch)(n:ℕ):data κ n=SignedHierarchyData.finiteDatum s.q s.L (n+2) (paddedCenters (f n) (ψ n) κ):=
    datum_eq_finiteDatum (f n) (ψ n) κ
  have hm (p:ℝ≥0∞)(κ:Branch)(n:ℕ):MemLp (data κ n) p volume:=by
    rw [hRep]
    exact OriginalFiniteDiskNorms.mem_finite _ _ _ _ _
  obtain ⟨M,_,hM⟩:=OriginalFiniteDiskNorms.uniform hqs hL
  have hBounds (κ:Branch)(n:ℕ):
      (eLpNorm (data κ n) 1 volume).toReal+(eLpNorm (data κ n) (ENNReal.ofReal s.q) volume).toReal≤M:=by
    rw [hRep]
    exact (hM _ _).1
  have hT (n:ℕ):T n∈Icc (0:ℝ) (1/4):=⟨(hGeom n).1.1.le,(hGeom n).1.2.le⟩
  have hAt (n:ℕ):T n∈Icc (0:ℝ) (T n):=⟨(hT n).1,le_rfl⟩
  have hSep (κ:Branch)(n:ℕ)(i j:Fin 4)(hne:i≠j):
      (1/2:ℝ)*d s.q s.L 0≤‖SourceFixedObservable.centers (μ κ n) (T n) i-
        SourceFixedObservable.centers (μ κ n) (T n) j‖:=by
    calc
      _=d s.q s.L 0/2:=by ring
      _≤_:=((hGeom n).2.1 (branchMode κ)).2.2.2 i j hne
  obtain ⟨t₀,ht₀,φ,hφ,hComp,σ,hσ,hObs⟩:=hObserve (hq₁:=hq₀) (data:=data)
    (d_pos s.q s.L 0) (by norm_num : (0:ℝ)<1/2) hh (Gamma_pos s.q s.L 0) (a_pos s.q s.L 0)
    hqs e (hm 1) (hm ⊤) hBounds centers₀ μ
    (fun κ n i=>coarsest_transport (f n) (ψ n) (Nat.succ_pos n) κ i) T hT hSep
    (fun κ n=>((hGeom n).2.1 (branchMode κ)).1)
    (fun κ n=>((hGeom n).2.1 (branchMode κ)).2.1)
    (fun κ n=>((hGeom n).2.1 (branchMode κ)).2.2.1)
    (fun n=>(hGeom n).2.2.1) (fun n=>(hGeom n).2.2.2.1) (fun n=>(hGeom n).2.2.2.2.1)
    (fun κ n i=>((hGeom n).2.2.2.2.2.1 (branchMode κ) (T n) (hAt n) i).1) ζ
    (fun κ n=>observable_partition (f n) (ψ n) κ (T n) ⟨(hT n).1,(hT n).2.trans (by norm_num)⟩)
    (fun κ n k hk hk₀=>level_zero_outside (f n) (ψ n) κ k (T n) _ (fun i=>
      ((hGeom n).2.2.2.2.2.2 (branchMode κ) (T n) (hAt n) k
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (Nat.pos_of_ne_zero hk₀) i).2))
  exact ⟨s,hsq,hL,hδ,hNum,hq₀,f,ψ,T,t₀,ht₀,φ,hφ,hComp,σ,hσ,hObs⟩

end EulerLean.Patch.OriginalFixedEulerObservable
