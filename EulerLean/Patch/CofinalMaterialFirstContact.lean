import EulerLean.Patch.CofinalMaterialSignedGrowth
import EulerLean.Patch.SelectedMaterialFirstContact

/-! On the original quiet and triggered families, a scheduled receiver
with a covered donor interval hits its positive expanding face or its
unit scaled impulse. One scale serves every finite cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalMaterialFirstContact
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedMaterialAuxiliaryComparison
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyMatchedLowerCoordinatePhaseC1
open QuietHierarchyEulerParameterFamily (Parameters)

/-- Fix the small donor discrepancy and the normalized remainder
tolerance before the scale. The original phase family at each finite
cutoff then has the logarithmic first-contact alternative on each
covered donor window satisfying the simultaneous geometric guards. -/
theorem exists_family {q Cfr hStar c rn ap δ : ℝ} (hq : 3 ≤ q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant ≤ Cfr) (hStarPos : 0 < hStar)
    (hc : 0 < c) (hcmax : c ≤ 1/4) (ε : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (degrees : Finset ℕ) (Lbase : ℝ) :
    ∃ CQ ≥ (1:ℝ), ∃ η₀ ∈ Ioo (0:ℝ) 1,
    let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧ ∃ Cpair ≥ (1:ℝ), ∃ Cstar ≥ (1:ℝ), ∃ K ≥ (16:ℝ),
    ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0, TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
    ∃ Λ > 0, ∃ sEnt > 0, ∃ Cr > 0, ∃ CbStable ≥ (1:ℝ),
    ∀ Cgeo ≥ (0:ℝ), ∃ Cz ≥ (1:ℝ), ∃ Mr > 0, ∃ ent > 0, ∃ A ≥ (1:ℝ),
    let ζ₀ := mStar/(32*Cz)
    let tol := mStar/(32*(1+2*A))
    0 < ζ₀ ∧ 0 < tol ∧ ∀ Csched ≥ (0:ℝ), ∀ Lrequest : ℝ,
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
    SelectedMaterialFirstContact.OnFamily q L B K ap δ rn CQ Λ Cpair Cstar Cgeo Cgeo Csched
      Cz Mr ent A (2*A) hStar tol N p u eQ eT := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,
    Λ,hΛ,J,hJ,Cg,hCg,τStar,hStar,hStrip,Cphase,hPhase,Cres,hRes,sEnt,hEnt,Cr,hCr,Cb,hCb,
    Cs,hCs,Cp,hCp,Cc,hCc,Ccentral,hCent,Cqs,hqs,Cqp,hqp,hStatic,Cfine,hFine,Cshape,hShape,Cy,hy,CphaseLower,hPhL,
    Cproj,hProj,CpMean,hMean,Cchart,hChart,Cpatch,hPatch,Clinear,hLin,Csh,hSh,Cph,hPh,Caction,hAct,Cu,hu,CuP,huP,hChoice⟩ :=
    CofinalMaterialSignedGrowth.exists_family hq hCfr hStarPos.le hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,?_⟩
  intro Cgeo hGeo
  obtain ⟨bound,hBound,rateBound,hRateBound,hScale⟩ := hChoice Cgeo hGeo
  obtain ⟨Cz,hCz,Mr,hMr,ent,hE,A,hA,hChoose⟩ := hScale Cgeo hGeo le_rfl Ctop hTop
  let tol := mStar/(32*(1+2*A))
  have hm := ReceiverShootingPhaseInterval.properties.1
  have hTol : 0 < tol := div_pos hm (by positivity)
  refine ⟨Cz,hCz,Mr,hMr,ent,hE,A,hA,div_pos hm (by positivity),hTol,?_⟩
  intro Csched hSched Lreq
  obtain ⟨L,hL,hNum,hWeighted,hAux,hFamilies⟩ := hChoose (2*A) le_rfl _ hStarPos Csched hSched tol hTol Lreq
  refine ⟨L,hL,hNum,hWeighted,hAux,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBud,hNeutral,hUpper,hStopped,hGrowth⟩ :=
    hFamilies N
  exact ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBud,
    SelectedMaterialFirstContact.from_original_family hq hNum.1 hE.le hStarPos le_rfl hGrowth⟩

end EulerLean.Patch.CofinalMaterialFirstContact
