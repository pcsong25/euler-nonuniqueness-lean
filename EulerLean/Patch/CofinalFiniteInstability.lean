import EulerLean.Patch.CofinalCommonInitialDatum
import EulerLean.Patch.OriginalFiniteDiskNorms

/-! The observable subsequence and the common-datum subsequence of
propositions 6.8 and 6.10. The actual finite cutoffs, the observed
times and the two Euler solutions are reindexed by the same maps. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalFiniteInstability
open Set Filter MeasureTheory Compactness Euler
open scoped ENNReal Topology

theorem on_observed {q L B t₀ γ:ℝ} {hq₀:1<q} (hq:3≤q) (hL:0<L)
    {data:Branch→ℕ→Plane→ℝ} (e:∀κ n,LagrangianEulerEvolution q hq₀ (data κ n))
    (c:Branch→ℕ→ℕ→Fin 4→Plane)
    (hdata:∀κ n,data κ n=SignedHierarchyData.finiteDatum q L (n+2) (c κ n))
    (hb:∀κ n j i,‖c κ n j i‖≤B)
    (heq:∀n j,j<n+1 → ∀i,c .trig n j i=c .quiet n j i)
    {φ:Plane→ℝ} (hφ:ContDiff ℝ (⊤:ℕ∞) φ) (hc:HasCompactSupport φ)
    (ht₀:0<t₀) (hγ:0<γ) (times:ℕ→ℝ) (σ:ℕ→ℕ) (hσ:StrictMono σ)
    (hobs:∀n,times (σ n)∈Icc t₀ (1/4) ∧
      Integrable (fun x=>φ x*((e .trig (σ n)).vorticity (times (σ n)) x-
        (e .quiet (σ n)).vorticity (times (σ n)) x)) volume ∧
      γ≤∫x,φ x*((e .trig (σ n)).vorticity (times (σ n)) x-
        (e .quiet (σ n)).vorticity (times (σ n)) x)) :
    ∃ρ:ℕ→ℕ,StrictMono ρ ∧ ∃b:ℕ→Fin 4→Plane,
      (∀κ j i,Tendsto (fun n=>c κ (σ (ρ n)) j i) atTop (𝓝 (b j i))) ∧
      HasCompactSupport (SignedHierarchyData.datum q L b) ∧
      FiniteInstabilityHypotheses q hq₀ (fun κ n=>data κ (σ (ρ n))) (fun κ n=>e κ (σ (ρ n)))
        (SignedHierarchyData.datum q L b) φ t₀ γ (fun n=>times (σ (ρ n))) :=by
  let J:=fun n=>σ n+1
  have hJ:Tendsto J atTop atTop:=tendsto_atTop_mono (fun n=>Nat.le_succ (σ n)) hσ.tendsto_atTop
  obtain ⟨ρ,hρ,b,hCQ,hCT,_,hCompact,_,_,hQuiet,hTrig⟩:=
    CofinalCommonInitialDatum.exists_same_datum_with_centers hq hL J hJ (fun n=>hb .quiet (σ n)) (fun n=>heq (σ n))
  let ν:=SignedHierarchyData.datum q L b
  have hPair (κ:Branch) :
      InitialLpConvergence (fun n=>data κ (σ (ρ n))) ν 1 le_rfl ∧
      InitialLpConvergence (fun n=>data κ (σ (ρ n))) ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₀) :=by
    simp_rw [hdata]
    cases κ with
    | quiet => exact hQuiet
    | trig => exact hTrig
  obtain ⟨M,hM,hNorm⟩:=OriginalFiniteDiskNorms.uniform hq hL
  have hB:0≤B:=(norm_nonneg _).trans (hb .quiet 0 0 0)
  have hCenters (κ:Branch):∀j i,Tendsto (fun n=>c κ (σ (ρ n)) j i) atTop (𝓝 (b j i)):=by
    cases κ with
    | quiet => exact hCQ
    | trig => exact hCT
  refine ⟨ρ,hρ,b,hCenters,hCompact,⟨hq,?_,⟨B+Scales.etaStar q L,add_pos_of_nonneg_of_pos hB (Scales.etaStar_pos q L),?_⟩,
    ⟨M,hM,?_⟩,fun κ=>(hPair κ).1,fun κ=>(hPair κ).2,hφ,hc,ht₀,hγ,?_,?_,?_⟩⟩
  · intro κ n
    rw [hdata]
    exact OriginalFiniteDiskNorms.mem_finite _ _ _ _ _
  · intro κ n
    rw [hdata]
    exact OriginalFiniteDiskNorms.support hq hL.le _ _ (hb κ _)
  · intro κ n
    rw [hdata]
    exact (hNorm _ _).2
  · intro n
    exact ⟨(hobs (ρ n)).1.1,(hobs (ρ n)).1.2.trans (by norm_num)⟩
  · exact fun n=>(hobs (ρ n)).2.1
  · exact fun n=>(hobs (ρ n)).2.2

end EulerLean.Patch.CofinalFiniteInstability
