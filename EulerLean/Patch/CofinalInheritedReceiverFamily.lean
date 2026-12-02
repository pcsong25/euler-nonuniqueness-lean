import EulerLean.Patch.SelectedInheritedReceiverEstimate

/-! At a single scale fixed before the truncation, the original quiet
selector and the triggered family have the inherited comparison of
printed p. 55 for every scheduled stopped receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalInheritedReceiverFamily
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedInheritedReceiverEstimate
open QuietHierarchyEulerParameterFamily (Parameters)

/-- Choose the source, material constants and comparison coefficient
before requesting the scale. Every finite cutoff on that scale keeps
its quiet reference, original angle family, top initialization, lower
matching, and short-clock comparison on those very evolutions. -/
theorem exists_family {q Cfr hStar c rn ap δ : ℝ} (hq : 3 ≤ q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant ≤ Cfr) (hStar₀ : 0 ≤ hStar)
    (hc : 0 < c) (hcmax : c ≤ 1/4) (ε : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (degrees : Finset ℕ) (Lbase : ℝ) :
    ∃ CQ ≥ (1:ℝ), ∃ η₀ ∈ Ioo (0:ℝ) 1,
    let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧ ∃ Cpair ≥ (1:ℝ), ∃ Cstar ≥ (1:ℝ), ∃ K ≥ (16:ℝ),
    ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0, TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
    ∃ Λ > 0, ∃ J ≥ (0:ℝ), ∃ Cg ≥ (1:ℝ), ∃ τStar > 0, Λ*τStar ≤ (1/4)/4 ∧
    ∃ Cphase > 0, ∃ Cres > 0, ∃ sEnt > 0, ∃ Cr > 0, ∃ CbStable ≥ (1:ℝ),
    ∀ Cgeo ≥ (0:ℝ), ∃ C ≥ (1:ℝ), ∀ Csched ≥ (0:ℝ), ∀ tol > 0, ∀ Lrequest : ℝ,
    ∃ L ≥ max Lbase Lrequest, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees ∧
    CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn CQ Cr ∧ AuxiliaryData q L sEnt u ∧
    ∀ N : ℕ,
    let hq₀ : 1 < q := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq
    ∃ eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p),
    ∃ p : Parameters q L B N, QuietData q L B δ rn CQ N eQ p ∧
    ∃ eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ),
    TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rpair Cpair Cstar K N p u eT ∧
    LowerMatchingData q L B N p u eQ eT ∧ InitialMeanData q L B N p u eT ∧
    HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L B δ c N p u eT ∧
    InitialAlignmentData q L B N p u eT ∧ InitialComparisonData q L B N p u eQ eT ∧
    SelectedCurrentConcentrationCapability q L B δ rn c CQ Cfr hStar sEnt N p u eQ eT ∧
    QuietStableData q L (2*CQ) CbStable N (QuietHierarchyInitialCarrier.tag eQ p) ∧
    QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (QuietHierarchyInitialCarrier.tag eQ p) ∧
    QuietPatchBudgetData q L δ rn (2*CQ) N (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p) ∧
    StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres C Csched tol N p u eQ eT := by
  obtain ⟨Cs,hCs,Cp,hCp,Cc,hCc,_,Cfine,hFine,Ccentral,hCentral,Cqs,hqs,Cqp,hqp,hStatic,_,hRest⟩ :=
    exists_aligned_fine_sharp_patch_constants hq hCfr hStar₀ hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  obtain ⟨Csh,hSh,Cph,hPh,Caction,hAct,CbStable,hCbStable,_,_,Cshape,hShape,Cy,hy,CphaseLower,hPhaseL,hRest⟩ := hRest
  obtain ⟨_,Cproj,_,CpMean,hMean,Cchart,_,Cpatch,hPatch,hRest⟩ := hRest
  obtain ⟨_,_,τStar,hStar,Λ,hΛ,Cg,hCg,J,hJ,hStrip,_,_,_,_,Cscaled,_,Cquad,_,Clinear,hLinear,Cres,hRes,
    Cphase,hPhase,sEnt,hEnt,hRest⟩ := hRest
  obtain ⟨η₀,hη₀,hη₁,CQ,hCQ,_,_,Rpair,hPair,hPair₁,hPair₂,_,_,_,_,_,_,_,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSource,Cstar,hCstar,Ltop,hBase,_,_,Cr,hCr,_,_,hSelect⟩ := hRest
  refine ⟨CQ,hCQ,η₀,⟨hη₀,hη₁⟩,Rpair,hPair,hPair₁,hPair₂,Cpair,hCpair,Cstar,hCstar,K,hK,
    a,ha,u,C₀,hC₀,hSource,Λ,hΛ,J,hJ,Cg,hCg,τStar,hStar,hStrip,Cphase,hPhase,Cres,hRes,sEnt,hEnt,Cr,hCr,CbStable,hCbStable,?_⟩
  intro Cgeo hGeo
  obtain ⟨Cf,hf,hJac⟩ := exists_shape_jacobian_bounds
  have hrn' : rn ≤ 1/32 := by linarith only [hrnmax,hapmax]
  obtain ⟨C,hC,hRate⟩ := of_original_family hq hδ hδmax hrn hrn' hap hK hGeo hCQ hf hJac
    hShape.le hqs.le hPhaseL.le hqp.le (zero_le_one.trans hy) hStatic (zero_le_one.trans hCg)
    hMean.le hSh.le hPh.le (zero_le_one.trans hAct) (zero_le_one.trans hPatch) hCs.le hCp.le
    (zero_le_one.trans hCc) (zero_le_one.trans hCentral) (zero_le_one.trans hLinear) (zero_le_one.trans hFine) hStar
  refine ⟨C,hC,?_⟩
  intro Csched hSched tol htol Lrequest
  obtain ⟨L₀,h₀⟩ := eventually_atTop.1 (hRate hSched htol)
  obtain ⟨L,hL,hNum,_,_,_,_,hWeighted,hAux,_,hFamilies⟩ := hSelect (max L₀ Lrequest)
  have hThresh := (le_max_right _ _).trans hL
  refine ⟨L,max_le (hBase.trans ((le_max_left _ _).trans hL)) ((le_max_right _ _).trans hThresh),
    hNum,hWeighted,hAux,?_⟩
  intro N
  obtain ⟨eQ,p,hQuiet,eT,hData,hCap⟩ := hFamilies N
  obtain ⟨hTop,hMatch,hMeans,hLine,hAlign,hComp,_,_,_,hOffset,_,_,_,hBudget,_,_,hConc,_,_,_,_,hStable,_⟩ := hData
  exact ⟨eQ,p,hQuiet,eT,hTop,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,
    h₀ L ((le_max_left _ _).trans hThresh) degrees hNum p u eQ eT hQuiet hTop.2.1 hMatch hCap⟩

end EulerLean.Patch.CofinalInheritedReceiverFamily
