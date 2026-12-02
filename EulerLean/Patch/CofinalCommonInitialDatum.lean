import EulerLean.Patch.CommonInitialDatum

/-! Common strong datum along the ACTUAL cofinal physical cutoff.
Source Proposition6.8 printed72: ONE fixed q/L and ONE common diagonal
extraction. The inclusive count is literally J(sigma(N))+1, including
observable-selected cutoffs; no cutoff is silently replaced by N.
This does not construct the finite shooting families or a nonunique pair. -/
noncomputable section
namespace EulerLean.Patch.CofinalCommonInitialDatum
open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem exists_same_datum_with_centers {q L B:ℝ} (hq:3≤q) (hL:0<L) (J:ℕ→ℕ) (hJ:Tendsto J atTop atTop) {c d:ℕ→ℕ→Fin 4→Plane}
    (hc:∀N n j,‖c N n j‖≤B) (he:∀N n,n<J N → ∀j,d N n j=c N n j):
    ∃σ:ℕ→ℕ,StrictMono σ ∧ ∃b:ℕ→Fin 4→Plane,
      (∀n j,Tendsto (fun N=>c (σ N) n j) atTop (𝓝 (b n j))) ∧
      (∀n j,Tendsto (fun N=>d (σ N) n j) atTop (𝓝 (b n j))) ∧
      (∀n j,‖b n j‖≤B) ∧ HasCompactSupport (SignedHierarchyData.datum q L b) ∧
      MemLp (SignedHierarchyData.datum q L b) 1 volume ∧
      MemLp (SignedHierarchyData.datum q L b) (ENNReal.ofReal q) volume ∧
      (Compactness.InitialLpConvergence
        (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (c (σ N)))
        (SignedHierarchyData.datum q L b) 1 le_rfl ∧
        Compactness.InitialLpConvergence
          (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (c (σ N)))
          (SignedHierarchyData.datum q L b) (ENNReal.ofReal q)
          (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq))) ∧
      (Compactness.InitialLpConvergence
        (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (d (σ N)))
        (SignedHierarchyData.datum q L b) 1 le_rfl ∧
        Compactness.InitialLpConvergence
          (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (d (σ N)))
          (SignedHierarchyData.datum q L b) (ENNReal.ofReal q)
          (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq))):=by
  obtain ⟨σ,hσ,b,hb,hcσ⟩ := CommonInitialDatum.exists_common hc
  have hJσ : Tendsto (fun N => J (σ N)) atTop atTop := hJ.comp hσ.tendsto_atTop
  have hdσ (n : ℕ) (j : Fin 4) : Tendsto (fun N => d (σ N) n j) atTop (𝓝 (b n j)) := by
    have heq : (fun N => d (σ N) n j) =ᶠ[atTop] (fun N => c (σ N) n j) := by
      filter_upwards [hJσ.eventually (eventually_gt_atTop n)] with N hN
      exact he (σ N) n hN j
    exact (tendsto_congr' heq).mpr (hcσ n j)
  have hK : Tendsto (fun N => J (σ N)+1) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_succ (J (σ N))) hJσ
  have hC := CommonInitialDatum.hierarchy_convergence_cutoff hq hL hK hcσ
  have hD := CommonInitialDatum.hierarchy_convergence_cutoff hq hL hK hdσ
  exact ⟨σ,hσ,b,hcσ,hdσ,hb,SignedHierarchyData.compact_datum hq hL hb,
    hC.1.limit_memLp,hC.2.limit_memLp,hC,hD⟩

theorem exists_same_datum {q L B:ℝ} (hq:3≤q) (hL:0<L) (J:ℕ→ℕ) (hJ:Tendsto J atTop atTop) {c d:ℕ→ℕ→Fin 4→Plane}
    (hc:∀N n j,‖c N n j‖≤B) (he:∀N n,n<J N → ∀j,d N n j=c N n j):
    ∃σ:ℕ→ℕ,StrictMono σ ∧ ∃b:ℕ→Fin 4→Plane,
      (∀n j,‖b n j‖≤B) ∧ HasCompactSupport (SignedHierarchyData.datum q L b) ∧
      MemLp (SignedHierarchyData.datum q L b) 1 volume ∧
      MemLp (SignedHierarchyData.datum q L b) (ENNReal.ofReal q) volume ∧
      (Compactness.InitialLpConvergence
        (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (c (σ N)))
        (SignedHierarchyData.datum q L b) 1 le_rfl ∧
        Compactness.InitialLpConvergence
          (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (c (σ N)))
          (SignedHierarchyData.datum q L b) (ENNReal.ofReal q)
          (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq))) ∧
      (Compactness.InitialLpConvergence
        (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (d (σ N)))
        (SignedHierarchyData.datum q L b) 1 le_rfl ∧
        Compactness.InitialLpConvergence
          (fun N=>SignedHierarchyData.finiteDatum q L (J (σ N)+1) (d (σ N)))
          (SignedHierarchyData.datum q L b) (ENNReal.ofReal q)
          (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq))) :=by
  obtain ⟨σ,hσ,b,_,_,ht⟩:=exists_same_datum_with_centers hq hL J hJ hc he
  exact ⟨σ,hσ,b,ht⟩

end EulerLean.Patch.CofinalCommonInitialDatum
