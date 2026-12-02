import EulerLean.Patch.CofinalMaterialAuxiliaryFamily
import EulerLean.Patch.SelectedMaterialSignedGrowth

/-! At a single scale fixed before the truncation, the original quiet
selector and the triggered family satisfy the material auxiliary
comparison and the signed material expanding equation for every
scheduled stopped receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalMaterialSignedGrowth
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedMaterialAuxiliaryComparison
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyMatchedLowerCoordinatePhaseC1
open QuietHierarchyEulerParameterFamily (Parameters)

/-- Select one scale before all cutoffs and phases. Both the
material auxiliary estimate and the signed growth estimate hold on the
actual finite families, with a common inherited entry tolerance. -/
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
    ∃ Cs > 0, ∃ Cp > 0, ∃ Cc ≥ (1:ℝ), ∃ Ccentral ≥ (1:ℝ), ∃ Cqs > 0, ∃ Cqp > 0,
    CoarseInternalQuadraticCapability Ccentral Cqs Cqp ∧
    ∃ Cfine ≥ (1:ℝ), ∃ Cshape > 0, ∃ Cy ≥ (1:ℝ), ∃ CphaseLower > 0, ∃ Cproj > 0, ∃ CpMean > 0,
    ∃ Cchart ≥ (1:ℝ), ∃ Cpatch ≥ (1:ℝ), ∃ Clinear ≥ (1:ℝ), ∃ Csh > 0, ∃ Cph > 0, ∃ Caction ≥ (1:ℝ),
    ∃ Cupper > 0, ∃ CupperProj > 0, ∀ Cgeo ≥ (0:ℝ), ∃ bound ≥ (1:ℝ), ∃ rateBound > 0,
    ∀ Cgeometry ≥ (0:ℝ), Cgeometry ≤ Cgeo → ∀ Cgrow ≥ (1:ℝ),
    ∃ Cz ≥ (1:ℝ), ∃ Mr > 0, ∃ ent > 0, ∃ A ≥ (1:ℝ), ∀ Cboot ≥ 2*A, ∀ hExit > 0,
    ∀ Csched ≥ (0:ℝ), ∀ tol > 0, ∀ Lrequest : ℝ,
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
    NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p) ∧
    UpperData q L δ Cupper CupperProj N (QuietHierarchyInitialCarrier.tag eQ p) ∧
    StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Cy Cshape CphaseLower
      (comparisonConstant Cy CphaseLower) Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear
      Csh Cph Caction bound rateBound Csched (mStar/16) N p u eQ eT ∧
    SelectedMaterialSignedGrowth.StoppedGrowth q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Cgeo Csched
      bound rateBound Cz Mr ent A Cboot hExit tol N p u eQ eT := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,
    Λ,hΛ,J,hJ,Cg,hCg,τStar,hStar,hStrip,Cphase,hPhase,Cres,hRes,sEnt,hEnt,Cr,hCr,Cb,hCb,
    Cs,hCs,Cp,hCp,Cc,hCc,Ccentral,hCent,Cqs,hqs,Cqp,hqp,hStatic,Cfine,hFine,Cshape,hShape,Cy,hy,CphaseLower,hPhL,
    Cproj,hProj,CpMean,hMean,Cchart,hChart,Cpatch,hPatch,Clinear,hLin,Csh,hSh,Cph,hPh,Caction,hAct,Cu,hu,CuP,huP,hChoice⟩ :=
    CofinalMaterialAuxiliaryFamily.exists_family hq hCfr hStar₀ hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,
    Λ,hΛ,J,hJ,Cg,hCg,τStar,hStar,hStrip,Cphase,hPhase,Cres,hRes,sEnt,hEnt,Cr,hCr,Cb,hCb,
    Cs,hCs,Cp,hCp,Cc,hCc,Ccentral,hCent,Cqs,hqs,Cqp,hqp,hStatic,Cfine,hFine,Cshape,hShape,Cy,hy,CphaseLower,hPhL,
    Cproj,hProj,CpMean,hMean,Cchart,hChart,Cpatch,hPatch,Clinear,hLin,Csh,hSh,Cph,hPh,Caction,hAct,Cu,hu,CuP,huP,?_⟩
  intro Ctail hTail
  obtain ⟨bound,hBound,rateBound,hRateBound,hSelect⟩ := hChoice Ctail hTail
  refine ⟨bound,hBound,rateBound,hRateBound,?_⟩
  intro Cgeometry hGeo hGeoT Cgrow hGrow
  obtain ⟨Cf,hf,hJac⟩ := exists_shape_jacobian_bounds
  have hrn' : rn ≤ 1/16 := by linarith only [hrnmax,hapmax]
  obtain ⟨Cz,hCz,Mr,hMr,ent,hEnt',A,hA,hGrowth⟩ := SelectedMaterialSignedGrowth.on_selected_stage
    (B:=HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)) (Cres:=Cres) (Cb:=Cb) hq hK ha hC₀ hap hapmax hδ hδmax
    hrn hrn' hCQ hPhase.le hf hJac hqs.le hShape.le (zero_le_one.trans hy) hStar hStatic (zero_le_one.trans hPair)
    hGrow hGeo hGeoT u hSource
  refine ⟨Cz,hCz,Mr,hMr,ent,hEnt',A,hA,?_⟩
  intro Cboot hBoot hExit hExit₀ Csched hSched tol hTol Lreq
  obtain ⟨L₀,h₀⟩ := eventually_atTop.1 (hGrowth Cboot hBoot hExit hExit₀ bound hBound Csched hSched tol hTol)
  have hEntry : 0 < mStar/16 := div_pos ReceiverShootingPhaseInterval.properties.1 (by norm_num)
  obtain ⟨L,hL,hNum,hWeighted,hAux,hF⟩ := hSelect (mStar/16) hEntry Csched hSched (max L₀ Lreq)
  have hR := (le_max_right _ _).trans hL
  refine ⟨L,max_le ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hR),hNum,hWeighted,hAux,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hNeutral,hUpper,hStopped⟩ := hF N
  exact ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hNeutral,hUpper,hStopped,
    h₀ L ((le_max_left _ _).trans hR) degrees hNum p eQ eT hQ hInit.2.1 hMatch hNeutral hUpper hBudget hStable hOffset hStopped⟩

end EulerLean.Patch.CofinalMaterialSignedGrowth
