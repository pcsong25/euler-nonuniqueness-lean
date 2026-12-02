import EulerLean.Patch.CofinalPreparedMaterialAuxiliaryFamily
import EulerLean.Patch.CofinalMaterialSignedGrowth
import EulerLean.Patch.OriginalJointPositiveCrossing
import EulerLean.Scales.OriginalSectionSchedule
import EulerLean.Patch.SelectedMaterialOrdinaryGeometry

/-! The initially outgoing donor and each later ordinary donor use their
own proved pair constants on one angular Euler family and one common scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalMaterialDonorWindows
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedMaterialAuxiliaryComparison
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyMatchedLowerCoordinatePhaseC1
open QuietHierarchyEulerParameterFamily (Parameters)

/-- Fix all shape, growth and tolerance constants before the common
scale. The two donor types retain their own pair, growth and full-age
constants. The prescribed error tolerances and both families of
logarithmic clocks are fixed before one scale and every cutoff. -/
theorem exists_family_with_quiet {q Cfr hStar c rn ap δ : ℝ} (hq : 3 ≤ q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant ≤ Cfr) (hStarPos : 0 < hStar) (hStarMax : hStar ≤ 1/32)
    (hc : 0 < c) (hcmax : c ≤ ap/4) (ε : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (degrees : Finset ℕ) (Lbase : ℝ) :
    ∃ CQ ≥ (1:ℝ), ∃ η₀ ∈ Ioo (0:ℝ) 1,
    let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧ ∃ Cpair ≥ (1:ℝ), ∃ Cstar ≥ (1:ℝ), ∃ K ≥ (16:ℝ),
    ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0, TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
    (∀ h : OriginalDonorScaleChoice.Admissible q rn ap δ, OriginalDonorScaleChoice.minimum B h ≤ K) ∧
    ∃ Λ > 0, ∃ sEnt > 0, ∃ Cr > 0, ∃ CbStable ≥ (1:ℝ),
    ∀ Ctail ≥ (0:ℝ), ∃ bound ≥ (1:ℝ), ∃ rateBound > 0,
    ∀ CpD CgD CgLocal : Fin 2 → ℝ,
    (∀ i,0≤CpD i) → (∀ i,1≤CgD i) → (∀ i,0≤CgLocal i ∧ CgLocal i≤Ctail) →
    ∃ Cz Mr ent A : Fin 2 → ℝ, (∀ i,1≤Cz i ∧ 0<Mr i ∧ 0<ent i ∧ 1≤A i) ∧
    ∀ tol : Fin 2 → ℝ,(∀ i,0<tol i ∧ tol i≤mStar/(32*(1+2*A i))) →
    ∀ Csched ≥ (0:ℝ), ∀ Lrequest : ℝ,
    ∃ L ≥ max Lbase Lrequest, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees ∧
    HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda) c δ rn CQ ∧
    CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn CQ Cr ∧ AuxiliaryData q L sEnt u ∧
    (∀ n : ℕ,0<epsilon q L n ∧ epsilon q L n≤1 ∧ (min (mStar/16) 1)*epsilon q L n<hStar) ∧
    (∀ n N : ℕ,Csched*OriginalSectionSchedule.duration q L n N<1) ∧ ∀ N : ℕ,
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
    (∀ i : Fin 2,SelectedMaterialOrdinaryGeometry.OnFamily q L B K ap δ rn CQ Λ (CpD i) (CgD i) (CgLocal i) Ctail Csched
      c Cfr sEnt bound rateBound (Cz i) (Mr i) (ent i) (A i) (2*A i) hStar (tol i) N p u eQ eT) := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,J,hJ,Cg,hCg,τStar,hτStar,hStrip,Cphase,hPhase,Cres,hRes,sEnt,hEnt,Cr,hCr,Cb,hCb,
    Cs,hCs,Cp,hCp,Cc,hCc,Ccentral,hCent,Cqs,hqs,Cqp,hqp,hStatic,Cfine,hFine,Cshape,hShape,Cy,hy,CphaseLower,hPhL,
    Cproj,hProj,CpMean,hMean,Cchart,hChart,Cpatch,hPatch,Clinear,hLin,Csh,hSh,Cph,hPh,Caction,hAct,Cu,hu,CuP,huP,hChoice⟩ :=
    CofinalPreparedMaterialAuxiliaryFamily.exists_family_with_quiet hq hCfr hStarPos.le hc (by linarith only [hcmax,hapmax]) ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,?_⟩
  intro Ctail hTail
  obtain ⟨bound,hBound,rateBound,hRateBound,hSelect⟩ := hChoice Ctail hTail
  refine ⟨bound,hBound,rateBound,hRateBound,?_⟩
  intro CpD CgD CgLocal hCpD hCgD hLocal
  obtain ⟨Cf,hf,hJac⟩ := exists_shape_jacobian_bounds
  let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
  have hrn' : rn ≤ 1/32 := by linarith only [hrnmax,hapmax]
  have hrn₁ : rn ≤ 1/16 := hrn'.trans (by norm_num)
  have hGChoice (i : Fin 2) := SelectedMaterialSignedGrowth.on_selected_stage_half_gap
    (B:=B) (Cres:=Cres) (Cb:=Cb) hq hK ha hC₀ hap hapmax hδ hδmax hrn hrn₁ hCQ hPhase.le
    hf hJac hqs.le hShape.le (zero_le_one.trans hy) hτStar hStatic (hCpD i) (hCgD i) (hLocal i).1 (hLocal i).2 u hSource
  choose Cz hCz Mr hMr ent hE A hA hGrowth using hGChoice
  have hUnit := SelectedOriginalUnitImpulseImprovement.from_stopped_estimate (B:=B) (Cgeo:=Ctail)
    hq hδ hδmax hrn hrn' hap hK hCQ hf hJac hShape.le hqs.le hPhL.le hqp.le (zero_le_one.trans hy) hStatic
    (zero_le_one.trans hCg) hMean.le hSh.le hPh.le (zero_le_one.trans hAct) (zero_le_one.trans hPatch)
    hCs.le hCp.le (zero_le_one.trans hCc) (zero_le_one.trans hCent) (zero_le_one.trans hLin) (zero_le_one.trans hFine) hτStar
  refine ⟨Cz,Mr,ent,A,fun i=>⟨hCz i,hMr i,hE i,hA i⟩,?_⟩
  intro tol hTol Csched hSched Lreq
  have hOrd (i : Fin 2) := SelectedMaterialOrdinaryGeometry.eventually_on_original_windows
    (B:=B) (Cfr:=Cfr) (Cpair:=CpD i) (Cgrow:=CgD i) (Ctail:=Ctail) (bound:=bound) (rateBound:=rateBound)
    (Λ:=Λ) (Mr:=Mr i) (ent:=ent i) (J:=J) (Cg:=Cg) (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres) (Cy:=Cy) (Cshape:=Cshape)
    (CphaseLower:=CphaseLower) (Ccompare:=comparisonConstant Cy CphaseLower) (Cproj:=Cproj) (CpMean:=CpMean)
    (Cchart:=Cchart) (Cpatch:=Cpatch) (Cfine:=Cfine) (Cs:=Cs) (Cp:=Cp) (Cc:=Cc) (Ccentral:=Ccentral)
    (Cqs:=Cqs) (Cqp:=Cqp) (Clinear:=Clinear) (Csh:=Csh) (Cph:=Cph) (Caction:=Caction)
    u hq ha hC₀ hSource hK (hCgD i) (hCpD i) (hLocal i).1 (hLocal i).2 hδ hδmax hrn hrnmax hap hapmax hcmax
    hCQ hStarPos hStarMax hEnt (zero_le_one.trans (hA i)) (by linarith only [hA i] : A i≤2*A i)
    hSched (hCz i) (hTol i).1.le (hTol i).2
  have hEach (i : Fin 2) := ((hGrowth i (2*A i) le_rfl hStar hStarPos bound hBound Csched hSched (tol i) (hTol i).1).and (hOrd i))
  obtain ⟨L₀,h₀⟩ := eventually_atTop.1 ((hUnit hStar hStarPos.le Csched hSched).and
    ((OriginalJointPositiveCrossing.eventually_entry_margin hq hStarPos).and
      ((OriginalSectionSchedule.eventually_inside_unit hq hSched).and (Filter.eventually_all.mpr hEach))))
  have hEntry : 0 < mStar/16 := div_pos ReceiverShootingPhaseInterval.properties.1 (by norm_num)
  obtain ⟨L,hL,hNum,hQuiet,hWeighted,hAux,hFamilies⟩ := hSelect (mStar/16) hEntry Csched hSched (max L₀ Lreq)
  have hR := (le_max_right _ _).trans hL
  obtain ⟨hU,hMargin,hUnitTime,hBoth⟩ := h₀ L ((le_max_left _ _).trans hR)
  refine ⟨L,max_le ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hR),hNum,hQuiet,hWeighted,hAux,hMargin,hUnitTime,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBud,hNeutral,hUpper,hStopped⟩ := hFamilies N
  have hUnitN := hU degrees hNum p u eQ eT hQ hInit.2.1 hMatch hStable hOffset hStopped
  refine ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBud,?_⟩
  intro i
  have hGrowthN := (hBoth i).1 degrees hNum p eQ eT hQ hInit.2.1 hMatch hNeutral hUpper hBud hStable hOffset hStopped
  exact (hBoth i).2 degrees hNum hAux p eQ eT hQ hInit.2.1 hMatch hConc hGrowthN hUnitN

/-- Compatibility projection: the original statement and every old output are unchanged. -/
theorem exists_family {q Cfr hStar c rn ap δ : ℝ} (hq : 3 ≤ q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant ≤ Cfr) (hStarPos : 0 < hStar) (hStarMax : hStar ≤ 1/32)
    (hc : 0 < c) (hcmax : c ≤ ap/4) (ε : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (degrees : Finset ℕ) (Lbase : ℝ) :
    ∃ CQ ≥ (1:ℝ), ∃ η₀ ∈ Ioo (0:ℝ) 1,
    let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧ ∃ Cpair ≥ (1:ℝ), ∃ Cstar ≥ (1:ℝ), ∃ K ≥ (16:ℝ),
    ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0, TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
    (∀ h : OriginalDonorScaleChoice.Admissible q rn ap δ, OriginalDonorScaleChoice.minimum B h ≤ K) ∧
    ∃ Λ > 0, ∃ sEnt > 0, ∃ Cr > 0, ∃ CbStable ≥ (1:ℝ),
    ∀ Ctail ≥ (0:ℝ), ∃ bound ≥ (1:ℝ), ∃ rateBound > 0,
    ∀ CpD CgD CgLocal : Fin 2 → ℝ,
    (∀ i,0≤CpD i) → (∀ i,1≤CgD i) → (∀ i,0≤CgLocal i ∧ CgLocal i≤Ctail) →
    ∃ Cz Mr ent A : Fin 2 → ℝ, (∀ i,1≤Cz i ∧ 0<Mr i ∧ 0<ent i ∧ 1≤A i) ∧
    ∀ tol : Fin 2 → ℝ,(∀ i,0<tol i ∧ tol i≤mStar/(32*(1+2*A i))) →
    ∀ Csched ≥ (0:ℝ), ∀ Lrequest : ℝ,
    ∃ L ≥ max Lbase Lrequest, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees ∧
    CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn CQ Cr ∧ AuxiliaryData q L sEnt u ∧
    (∀ n : ℕ,0<epsilon q L n ∧ epsilon q L n≤1 ∧ (min (mStar/16) 1)*epsilon q L n<hStar) ∧
    (∀ n N : ℕ,Csched*OriginalSectionSchedule.duration q L n N<1) ∧ ∀ N : ℕ,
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
    (∀ i : Fin 2,SelectedMaterialOrdinaryGeometry.OnFamily q L B K ap δ rn CQ Λ (CpD i) (CgD i) (CgLocal i) Ctail Csched
      c Cfr sEnt bound rateBound (Cz i) (Mr i) (ent i) (A i) (2*A i) hStar (tol i) N p u eQ eT) := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,hFamily⟩ := exists_family_with_quiet hq hCfr hStarPos hStarMax hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,?_⟩
  intro Ctail hTail
  obtain ⟨bound,hBound,rateBound,hRate,hSelect⟩ := hFamily Ctail hTail
  refine ⟨bound,hBound,rateBound,hRate,?_⟩
  intro CpD CgD CgLocal hCpD hCgD hLocal
  obtain ⟨Cz,Mr,ent,A,hData,hPick⟩ := hSelect CpD CgD CgLocal hCpD hCgD hLocal
  refine ⟨Cz,Mr,ent,A,hData,?_⟩
  intro tol hTol Csched hSched Lrequest
  obtain ⟨L,hL,hNum,_hQuiet,hRest⟩ := hPick tol hTol Csched hSched Lrequest
  exact ⟨L,hL,hNum,hRest⟩

end EulerLean.Patch.CofinalMaterialDonorWindows
