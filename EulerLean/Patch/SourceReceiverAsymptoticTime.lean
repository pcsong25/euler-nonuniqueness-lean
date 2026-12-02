import EulerLean.Patch.CofinalInheritedMaterialDonorWindows
import EulerLean.Patch.OriginalReceiverMeasuredTime
import EulerLean.Patch.OriginalMeasuredPhaseInputs

/-! Source(5.26): arbitrary accuracy on the same original family.
The fixed shooting price is never used as a vanishing entry allowance.
The retained family supplies the genuinely arbitrary inherited tolerance.
Section/Arc arguments below are the actual previously proved endpoints,
not a clock law or an assumed new evolution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceReceiverAsymptoticTime
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open CanonicalSpatialRescaling CorrectedEnergyStatic ClusterCorrectedTransport
open SourceNormalizationJetsC1 OriginalOrdinaryArcStages
open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity MaterialCombinedGeometricStop
open OriginalMaterialDonorQuery MaterialGeometricFirstExit
open HierarchyQuietSelectedCurrentConcentrationC1 WeightedWienerSpace ReceiverFineWeightedIntegral
open ReceiverMaterialSupremum SelectedMaterialSignedGrowth
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open QuietHierarchyEulerParameterFamily (Parameters)
open PresectionReceiverTail PresectionDonorCoverage OriginalFirstCompactArc
open ReceiverShootingPhaseInterval CurrentWeightedDifferenceIntegral SignedCoefficient
open scoped ENNReal Topology
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedMaterialAuxiliaryComparison
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyMatchedLowerCoordinatePhaseC1
open QuietHierarchyEulerParameterFamily (Parameters)



/-- A genuine clock statement at the same proved signed section and
measured arc. It is an OUTPUT of the family theorem; no incoming clock
or inherited estimate certificate is part of that construction. -/
def SectionClock
    (q L B δ rn C A Mr hStar Csched ap Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate K
      Rp Cp Cgrow Cgeo Λ Cboot Cz σ accuracy:ℝ) (N:ℕ) {hq₀:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p:Parameters q L B N) (u:ℝ→VortexState)
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
    ∀(ψ:ℝ)(k:ℕ),k+1<N→
    let n:=k+1
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    ∀(te ent V θ ζ tol bound rateBound c Cfr sEnt:ℝ)(φQ:ℝ→ℝ),
    0≤te→0≤ent→time te τ V≤1→te/τ≤1→te/τ+V≤Csched*(1+ell q L n)→
    time te τ V≤Csched*(∑j∈Finset.Icc n N,tau q L j*(1+ell q L j))→
    te≤Csched*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j))→
    (0<te→CompactThrough q L Cgeo te (n+1) (μ 1))→
    (0<te→∀m,n+1≤m→m+1≤N→ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1))→
    (∀t∈Icc (0:ℝ) te,|physicalDifference q L n μ t|≤hStar/2)→
    Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound
      N n Ω μ μ₀ u φQ→
    ∀(uRef:ℝ→VortexState)(qSection:Circle),
    let ta:=firstTime (physicalDifference q L n μ) hStar
    ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate K
      Rp Cp Cgrow σ ta N k Ω μ μ₀ uRef u qSection→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    0≤tol→tol≤σ→
    (∃x∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi)→
    ∃v∈Ioo ent V,time te τ v=ta ∧
      let ν:=SourceNormalizationExteriorC1.components ta τ (d q L n) (μ 1 n)
      let Y:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
      ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Y sout)=8*K^2 ∧
        (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Y s)=8*K^2→s=sout) ∧
        |time ta τ sout/τ-
          (te/τ+ell q L n/lambda+
            ((Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda+Ta)-
              Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)|≤
          (2/(lambda*ReceiverShootingPhaseInterval.mStar))*(Cz*ζ)+accuracy


private theorem inherited_mono {q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Centry Csched small large:ℝ}
    {N:ℕ}{hq₀:1<q}{p:Parameters q L B N}{u:ℝ→VortexState}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hε:∀n,0≤epsilon q L n) (hle:small≤large)
    (h:SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Centry Csched small N p u eQ eT):
    SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Centry Csched large N p u eQ eT:=by
  intro ψ n hn T te hT hT1 hte hEnd hSchT hSchE
  dsimp only
  intro hMacro hBox hCore hGap hHigh hVar hAdj hDeep
  obtain ⟨Φ,G,hPhase,hRows,hJets,hClosed,hGraph,hSharp,hW0,hBound,hExp0,hExp1,hW,hD⟩:=
    h ψ n hn T te hT hT1 hte hEnd hSchT hSchE hMacro hBox hCore hGap hHigh hVar hAdj hDeep
  have hPay:small*epsilon q L n≤large*epsilon q L n:=mul_le_mul_of_nonneg_right hle (hε n)
  exact ⟨Φ,G,hPhase,hRows,hJets,hClosed,hGraph,hSharp,hW0,hBound,hExp0,
    hExp1.trans_le (add_le_add_right hle 1),hW.trans hPay,hD.trans hPay⟩

/-- Source-ordered arbitrary clock accuracy on one actual family. The inherited
allowance is produced from the original carriers, independently of the
fixed shooting price; the coefficient of ζ precedes every accuracy. -/
theorem exists_family {q Cfr hStar c rn ap δ : ℝ} (hq : 3 ≤ q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant ≤ Cfr) (hStarPos : 0 < hStar) (hStarMax : hStar ≤ 1/32)
    (hc : 0 < c) (hcmax : c ≤ ap/4) (ε : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (degrees : Finset ℕ) (Lbase : ℝ) :
    ∃ CQ ≥ (1:ℝ), ∃ η₀ ∈ Ioo (0:ℝ) 1,
    let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧ ∃ Cpair ≥ (1:ℝ), ∃ Cstar ≥ (1:ℝ), ∃ K ≥ (16:ℝ),
    ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0, TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
    (∀ h : OriginalDonorScaleChoice.Admissible q rn ap δ, OriginalDonorScaleChoice.minimum B h ≤ K) ∧
    ∃ Λ > 0, ∃ J ≥ (0:ℝ), ∃ Cg ≥ (1:ℝ), ∃ τStar > 0,
    ∃ Cphase > 0, ∃ Cres > 0, ∃ sEnt > 0, ∃ Cr > 0, ∃ CbStable ≥ (1:ℝ),
    ∀ Ctail ≥ (0:ℝ), ∃ bound ≥ (1:ℝ), ∃ rateBound > 0, ∃ Centry ≥ (1:ℝ),
    ∀ CpD CgD CgLocal : Fin 2 → ℝ,
    (∀ i,0≤CpD i) → (∀ i,1≤CgD i) → (∀ i,0≤CgLocal i ∧ CgLocal i≤Ctail) →
    ∃ Cz Mr ent A : Fin 2 → ℝ, (∀ i,1≤Cz i ∧ 0<Mr i ∧ 0<ent i ∧ 1≤A i) ∧
    ∀ Csched ≥ (0:ℝ),
    ∀ Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate Rarc Carc Garc : Fin 2 → ℝ,
    (∀ i,0≤Tplus i ∧ 0≤Ctime i ∧ 0<Cstate i) →
    ∀ accuracy > 0, ∃ σ : Fin 2 → ℝ,
    (∀ i,0<σ i ∧ σ i≤mStar/(32*(1+2*A i))) ∧
    ∀ tol : Fin 2 → ℝ,(∀ i,0<tol i ∧ tol i≤σ i) → ∀ Lrequest : ℝ,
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
      c Cfr sEnt bound rateBound (Cz i) (Mr i) (ent i) (A i) (2*A i) hStar (tol i) N p u eQ eT) ∧
    SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Ctail CQ Λ J Cg τStar Cphase Cres
      Centry Csched (min (σ 0) (σ 1)) N p u eQ eT ∧
    (∀ i : Fin 2,SectionClock q L B δ rn CQ (A i) (Mr i) hStar Csched ap
      (Tplus i) (Ta i) (b i) (δarc i) (cstar i) (CgeoArc i) (CArc i) (Ctime i) (Cstate i) K
      (Rarc i) (Carc i) (Garc i) Ctail Λ (2*A i) (Cz i) (σ i) accuracy N eQ p u eT) := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,J,hJ,Cg,hCg,τStar,hτStar,Cphase,hPhase,Cres,hRes,sEnt,hEnt,Cr,hCr,Cb,hCb,hChoice⟩ :=
    CofinalInheritedMaterialDonorWindows.exists_family hq hCfr hStarPos hStarMax hc hcmax ε hε hδ hδmax
      hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CQ,hCQ,η₀,hη,Rp,hR,hRrn,hRap,Cpair,hPair,Ctop,hTop,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,J,hJ,Cg,hCg,τStar,hτStar,Cphase,hPhase,Cres,hRes,sEnt,hEnt,Cr,hCr,Cb,hCb,?_⟩
  intro Ctail hTail
  obtain ⟨bound,hBound,rateBound,hRateBound,Centry,hCentry,hDonors⟩:=hChoice Ctail hTail
  refine ⟨bound,hBound,rateBound,hRateBound,Centry,hCentry,?_⟩
  intro CpD CgD CgLocal hCpD hCgD hLocal
  obtain ⟨Cz,Mr,ent,A,hConstants,hSelect⟩:=hDonors CpD CgD CgLocal hCpD hCgD hLocal
  refine ⟨Cz,Mr,ent,A,hConstants,?_⟩
  intro Csched hSched Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate Rarc Carc Garc hArcConstants accuracy hAccuracy
  let B:=HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
  have hrn₁:rn≤1/16:=by linarith only [hrnmax,hapmax]
  have hClocks (i:Fin 2):=OriginalReceiverMeasuredTime.for_accuracy
    (B:=B) (ε:=ε) (η:=η₀) (A:=A i) (Mr:=Mr i) (C₀:=C₀) (Csched:=Csched) (ap:=ap)
    (Tplus:=Tplus i) (Ta:=Ta i) (b:=b i) (δarc:=δarc i) (cstar:=cstar i)
    (CgeoArc:=CgeoArc i) (CArc:=CArc i) (Ctime:=Ctime i) (Cstate:=Cstate i)
    (Rp:=Rarc i) (Cp:=Carc i) (Cgrow:=Garc i) (Cgeo:=Ctail) (Λ:=Λ) (J:=J) (Cg:=Cg)
    (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres) (Centry:=Centry) (Cboot:=2*A i)
    hq hδ hδmax hrn hrn₁ hCQ (by linarith only [(hConstants i).2.2.2])
    (hConstants i).2.1.le hStarPos hC₀.le hStarMax (hArcConstants i).1 (hArcConstants i).2.1
    (hArcConstants i).2.2 (by linarith only [(hConstants i).2.2.2]) hAccuracy
  choose σ hσ hσMax hClock using hClocks
  refine ⟨σ,fun i=>⟨hσ i,hσMax i⟩,?_⟩
  intro tol hTol Lreq
  obtain ⟨Lclock,hLclock⟩:=eventually_atTop.1 (Filter.eventually_all.mpr hClock)
  have hTolMax (i:Fin 2):0<tol i ∧ tol i≤mStar/(32*(1+2*A i)):=
    ⟨(hTol i).1,(hTol i).2.trans (hσMax i)⟩
  have hMin:0<min (σ 0) (σ 1):=lt_min (hσ 0) (hσ 1)
  obtain ⟨L,hL,hNum,hQuiet,hWeighted,hAux,hMargin,hUnitTime,hFamilies⟩:=
    hSelect tol hTolMax (min (σ 0) (σ 1)) hMin Csched hSched (max Lclock Lreq)
  have hReq:(max Lclock Lreq)≤L:=(le_max_right _ _).trans hL
  refine ⟨L,max_le ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hReq),
    hNum,hQuiet,hWeighted,hAux,hMargin,hUnitTime,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBud,hOn,hInherited⟩:=hFamilies N
  refine ⟨eQ,p,hQ,eT,hInit,hMatch,hMeans,hLine,hAlign,hComp,hConc,hStable,hOffset,hBud,hOn,hInherited,?_⟩
  intro i
  have hSmall:min (σ 0) (σ 1)≤σ i:=by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hInheritedI:=inherited_mono (fun n=>(hMargin n).1.le) hSmall hInherited
  have hC:=hLclock L ((le_max_left _ _).trans hReq) i degrees hNum hQ hInit.2.1 hMatch ha hSource hInheritedI
  intro ψ k hk
  dsimp only
  intro te ent' V θ ζ tol' bound' rateBound' c' Cfr' sEnt' φQ hte hEnt' hDeadline hAge hSchedule
    hScheduleT hScheduleE hCompact hDeep hPre hSection uRef qSection hArcData hζ hTol0 hTolσ hRelative
  exact hC ψ k hk te ent' V θ ζ tol' (Cz i) bound' rateBound' c' Cfr' sEnt' φQ
    hte hEnt' hDeadline hAge hSchedule hScheduleT hScheduleE hCompact hDeep hPre hSection uRef qSection hArcData
    hζ (hConstants i).1 hTol0 hTolσ hRelative

end EulerLean.Patch.SourceReceiverAsymptoticTime
