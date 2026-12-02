import EulerLean.Patch.TriggeredHierarchyTopInitializationUniformC1

/-! Choose the outgoing source orbit above a prescribed section threshold
before selecting a cofinal scale or a finite truncation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalTopInitializationAbove
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredHierarchyInitialData TriggeredHierarchyTopInitializationUniformC1
open scoped ENNReal Topology

/-- Uniform top initialization with the required lower bound on the very
same section radius parameter used to select the outgoing orbit. -/
theorem exists_above {q rn ap δ : ℝ} (hq : 3 ≤ q) (hrn : 0 < rn) (hap : 0 < ap)
    (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (B Lbase Kmin : ℝ) :
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧
      ∃ δPair > 0, δPair ≤ 1 ∧ ∃ ηPair > 0, ηPair < 1 ∧ ηPair < Rpair ∧ ∃ Cpair ≥ 1,
      ∃ K : ℝ, 16 ≤ K ∧ Kmin ≤ K ∧ ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0,
        SelectedSourceData K a C₀ u ∧ ∃ Cstar ≥ 1, ∃ L₀ : ℝ, Lbase ≤ L₀ ∧ 0 ≤ L₀ ∧
        ∀ L : ℝ, L₀ ≤ L →
          (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧
          (∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) ∧
          (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < ηPair ∧
            Scales.eta q L n < rn ∧ Scales.eta q L n < 1) ∧
          (∀ n : ℕ, Scales.a q L n + max 2 ‖centralState (u 0).1 (u 0).2‖*Scales.d q L n ≤ δ*Scales.R L n/2) ∧
          136*Scales.h L^Scales.beta q < δ ∧
          Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/2) K < δPair ∧
          ∀ n : ℕ, Cstar*((Scales.eta q L n)^2+320*Scales.h L^Scales.beta q) ≤ 1/8) ∧
          ∀ (N : ℕ) (p : Parameters q L B N),
            ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
                (initial q L B p (u 0) ψ),
              TopInitializationData q L B rn ap Rpair Cpair Cstar K N p u
                (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e := by
  obtain ⟨Rpair,hRpair,hRrn,hRap,δPair,hδPair,hδPair1,ηPair,hηPair,hηPair1,hηRpair,Cpair,hCpair,hFactory⟩ :=
    TriggeredHierarchyTopOutgoingPrefixC1.exists_constants hrn hap hapmax hrnmax
  obtain ⟨K,hKmin,hNumerical⟩ := Scales.TriggeredOutgoingInitialParameters.exists_threshold
    hq hap (half_pos hap) hδPair hδ hηPair hrn B Kmin
  have hK : 16 ≤ K := (le_max_left 16 Kmin).trans hKmin
  obtain ⟨a,ha,u,hu,hA,hV,hU,hC,hR,hDir,C₀,hC₀,hFull,hInitial⟩ :=
    TriggeredHierarchyInitialData.exists_source_family K hK
  obtain ⟨Cstar,hCstar,hGiven⟩ := hFactory K hK
  obtain ⟨L₀,hL₀,hL₀0,hLater⟩ := hNumerical K le_rfl (u 0) Cstar hCstar Lbase
  refine ⟨Rpair,hRpair,hRrn,hRap,δPair,hδPair,hδPair1,ηPair,hηPair,hηPair1,hηRpair,
    Cpair,hCpair,K,hK,(le_max_right 16 Kmin).trans hKmin,a,ha,u,C₀,hC₀,⟨hu,hA,hV,hU,hC,hR,hDir,hFull,hInitial⟩,
    Cstar,hCstar,L₀,hL₀,hL₀0,?_⟩
  intro L hL
  have hNum := hLater L hL
  refine ⟨hNum,?_⟩
  intro N p
  obtain ⟨e,hE,he,hPart,hOriginalFactory,hMoment,hContinuous,hLower⟩ :=
    TriggeredHierarchyEulerParameterFamily.exists_family p (u 0) hq
  obtain ⟨hL8,hScale,hWidth,hEta,hMargin,hSmall,hCost,hGrowth⟩ := hNum
  have hComparison := hGiven hq hL8 hScale hδ hδmax hSmall hWidth
    (fun k _ => (hEta k).2.1) hCost.le (hGrowth N) ha u hu hA hV hU hC hR hDir p hMargin he
  exact ⟨e,hE,he,hPart,hOriginalFactory,hMoment,hContinuous,hLower,hComparison⟩

end EulerLean.Patch.OriginalTopInitializationAbove
