import EulerLean.Patch.CofinalContinuousFirstReceiver
import EulerLean.Patch.OriginalFirstArcAngles

/-! One original parameter interval and one hierarchy scale produce
the first measured ordinary outgoing section for every cutoff with a
further receiver. Keep the finite material estimates for later stages. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalMeasuredFirstReceiver
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedMaterialAuxiliaryComparison
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyMatchedLowerCoordinatePhaseC1
open QuietHierarchyEulerParameterFamily (Parameters)

open OriginalReceiverStoppedCharts MaterialReceiverSectionPhase OriginalFirstReceiverCrossing StoppedWeightedReceiverCrossing

open OriginalSectionTimeContinuity OriginalMaterialDonorQuery SourceNormalizationJetsC1
open MaterialCombinedGeometricStop MaterialGeometricFirstExit OriginalStageSeparation
open scoped Topology

open OriginalFixedOrdinaryArcFamily (Arc ReferenceData Ready EntrySmall)

private def ArcSupply (q B δ rn ap c C Cfr hStar sEnt K : ℝ) (u : ℝ→VortexState) (P : Arc) : Prop :=
    ∀ target>0,∃ threshold>0,∀ Lrequest : ℝ,
      ∃ L₀≥Lrequest,∀ L≥L₀,EntrySmall q L B C threshold ∧
      ∀ {ε η : ℝ} (degrees : Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees →
      ∀ {N : ℕ} {hq₀ : 1<q}
        (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
        (p : Parameters q L B N)
        (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
      QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
      LowerMatchingData q L B N p u eQ eT → Ready q L B δ rn ap c C Cfr hStar sEnt K threshold target u P N eQ p eT

private def TopSupply (q B δ rn ap Rm Cm Gm K : ℝ) (u : ℝ→VortexState) : Prop :=
  ∀ Lbase:ℝ,∃ L₀≥Lbase,∀ L≥L₀,Real.log 8≤L ∧ ∀ {N:ℕ} {hq₀:1<q} (p:Parameters q L B N)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e →
      OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rm Cm Gm K N p u e

set_option maxHeartbeats 2400000 in
/-- The first positive receiver and its entire following compact arc on
the original angular interval, with one scale before all finite cutoffs.
For N=1 the first receiver already is the final index zero. -/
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
    ∃ Rt>0,Rt<3*rn/4 ∧ Rt≤ap/64 ∧ ∃ CpTop≥(1:ℝ),∃ CgTop≥(1:ℝ),
    ∃ P : Arc,ReferenceData hStar K ap rn a u P ∧
    let CpNext := P.Cpair
    let CgNext := P.Cgrowth
    let Cgeo := P.Cgeometry
    let Ctail := P.Ccover
    let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax (by norm_num : (0:ℝ)≤2)
    let Rmix := f.choose
    let Cmix := f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose
    ∃ Gmix≥(1:ℝ),Rmix≤ap/64 ∧
    let CpD := fun i : Fin 2 => if i=0 then CpTop else CpNext
    let CgD := fun i : Fin 2 => if i=0 then CgTop else CgNext
    let CgLocal := fun i : Fin 2 => if i=0 then (0:ℝ) else Cgeo
    ∃ bound ≥ (1:ℝ), ∃ rateBound>0,
    ∃ Cz Mr ent A : Fin 2 → ℝ, (∀ i,1≤Cz i ∧ 0<Mr i ∧ 0<ent i ∧ 1≤A i) ∧
    ∀ tol : Fin 2 → ℝ,(∀ i,0<tol i ∧ tol i≤mStar/(32*(1+2*A i))) →
    ∀ target>0,∃ threshold>0,∀ Lrequest : ℝ,
    let Tplus := P.Tplus
    let Csched := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus ent
    ∃ L ≥ max Lbase Lrequest, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees ∧
    HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda) c δ rn CQ ∧
    CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn CQ Cr ∧ AuxiliaryData q L sEnt u ∧
    (∀ n : ℕ,0<epsilon q L n ∧ epsilon q L n≤1 ∧ (min (mStar/16) 1)*epsilon q L n<hStar) ∧
    (∀ n N : ℕ,Csched*OriginalSectionSchedule.duration q L n N<1/4) ∧ EntrySmall q L B CQ threshold ∧ ∀ N : ℕ,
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
    Ready q L B δ rn ap c CQ Cfr hStar sEnt K threshold target u P N eQ p eT ∧
    OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rmix Cmix Gmix K N p u eT ∧
    ∀ k : Fin (N+1),(k:ℕ)+1=N →
      ∃ φ : ℝ → ℝ,QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ ∧
      (∀ x ∈ Icc psiMinus psiPlus,
        let ψ := x-φ 0-Real.pi/4
        let Ω := fun b : Fin 2 => if b=0 then (eQ p).vorticity else (eT ψ).vorticity
        let μ := fun b : Fin 2 => if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
        let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
        let V := schedule lambda (ent 0) cw hStar*(1+ell q L k)
        relative (μ 1) k 0 ψ φ=x ∧ Section q L δ rn c CQ Cfr sEnt Λ 0 (ent 0) V ψ 0 (tol 0) (Cz 0) (Mr 0)
          (A 0) (2*A 0) hStar bound rateBound N k Ω μ μ₀ u φ) ∧
      let D := fun (x:Icc psiMinus psiPlus)=>physicalDifference q L k
        (fun b:Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else
          TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ((x:ℝ)-φ 0-Real.pi/4))
      Continuous (fun x=>firstTime (D x) hStar) ∧ (∀ x,
        let T := firstTime (D x) hStar
        T∈Ioo (0:ℝ) 1 ∧ D x T=hStar ∧ (∀ t∈Ico (0:ℝ) T,D x t<hStar) ∧
          ∃ v : ℝ,HasDerivAt (D x) v T ∧ (lambda/4*hStar)/tau q L k≤v ∧ 0<v ∧
            ∀ᶠ z in 𝓝[>] T,hStar<D x z) ∧ ∀ j : ℕ,(k:ℕ)=j+1 →
        OriginalFirstArcAngles.Family q L B δ rn ap c CQ Cfr hStar sEnt K target Csched P N j u eQ p eT φ := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,hFamily⟩ :=
    CofinalContinuousFirstReceiver.exists_family_with_quiet hq hCfr hStarPos hStarMax hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
  have ranges : OriginalDonorScaleChoice.Admissible q rn ap δ := ⟨hq,hrn,hap,hapmax,hrnmax,hδ,hδmax⟩
  have hPaid := hScaleK ranges
  have hh16 : hStar<1/16 := by linarith only [hStarMax]
  have hSup : ∃ P : Arc,ReferenceData hStar K ap rn a u P ∧ ArcSupply q B δ rn ap c CQ Cfr hStar sEnt K u P :=
    @OriginalFixedOrdinaryArcFamily.exists_later q B δ rn ap c CQ Cfr hStar sEnt K a C₀
      ranges hPaid ha u hSource hStarPos hh16 hCQ
  obtain ⟨P,hP,hOrd⟩ := hSup
  have hInfo := hP
  obtain ⟨_,_,hTa,_,hLong,_,_,_,_,_,_,_,hGeo,_,_,_,_,_,_,hCpN,hCgN,_,_,_,_,_,hTail,_⟩ := hInfo
  let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax (by norm_num : (0:ℝ)≤2)
  have hRmix : f.choose≤ap/64 := by
    simpa only [div_div,show (2:ℝ)*32=64 by norm_num] using f.choose_spec.2.2.1
  let Cm := f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose
  have hMk : ∃ G≥(1:ℝ),TopSupply q B δ rn ap f.choose Cm G K u := by
    let result := @OriginalMixedTopPastCoverage.exists_scale q δ rn ap B K hq hδ hδmax hrn hap hapmax hrnmax
      (OriginalDonorScaleChoice.mixed_threshold_le B ranges hPaid)
    exact ⟨result.choose,result.choose_spec.1,result.choose_spec.2 a ha u C₀ hSource⟩
  obtain ⟨Gmix,hGmix,hMixed⟩ := hMk
  obtain ⟨bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,hPick⟩ := hFamily P.Cpair P.Cgrowth P.Cgeometry P.Ccover
    (zero_le_one.trans hCpN) hCgN (by linarith only [hGeo]) hTail
  refine ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,P,hP,Gmix,hGmix,hRmix,
    bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,?_⟩
  let Cs := OriginalReceiverSectionSchedule.coefficient lambda cw hStar P.Tplus ent
  have hPlus := (hTa.trans hLong).le
  have hCs : 0≤Cs := OriginalReceiverSectionSchedule.coefficient_nonneg (hData 0).2.2.1.le hPlus
  obtain ⟨La,hAngles⟩ := eventually_atTop.1 (OriginalFirstArcAngles.eventually_on_angles (B:=B) (Cfr:=Cfr)
    hq hδ hδmax hrn hrnmax hap hapmax hcmax hCQ hStarPos hEnt ent (hData 0).2.2.1 u P hP)
  obtain ⟨Lq,hQuarter⟩ := eventually_atTop.1 (OriginalSectionSchedule.eventually_inside_unit hq (mul_nonneg (by norm_num : 0≤(4:ℝ)) hCs))
  intro tol hTol target hTarget
  obtain ⟨threshold,hThreshold,hReady⟩ := hOrd target hTarget
  refine ⟨threshold,hThreshold,?_⟩
  intro Lrequest
  obtain ⟨Lm,hLm,hMixedAt⟩ := hMixed (max Lrequest (max La Lq))
  obtain ⟨Lo,hLo,hOrdAt⟩ := hReady Lm
  obtain ⟨L,hL,hNum,hQuiet,hWeighted,hAux,hMargins,_hDuration,hFull⟩ := hPick tol hTol P.Tplus hPlus Lo
  have hLoL := (le_max_right _ _).trans hL
  have hLmL := hLo.trans hLoL
  have hReq := hLm.trans hLmL
  have hCost (n N:ℕ) : Cs*OriginalSectionSchedule.duration q L n N<1/4 := by
    have h := hQuarter L ((le_max_right La Lq).trans ((le_max_right _ _).trans hReq)) n N
    nlinarith only [h]
  obtain ⟨hSmall,hOrdNow⟩ := hOrdAt L hLoL
  refine ⟨L,max_le ((le_max_left _ _).trans hL) ((le_max_left _ _).trans hReq),hNum,hQuiet,hWeighted,hAux,hMargins,hCost,hSmall,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,eT,hInit,hMatch,hMean,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hBoth,hFirst⟩ := hFull N
  have hOrdinary := hOrdNow degrees hNum eQ p eT hQ hInit.2.1 hMatch
  have hTop := (hMixedAt L hLmL).2 p hInit.2.1
  refine ⟨eQ,p,hQ,eT,hInit,hMatch,hMean,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hBoth,hOrdinary,hTop,?_⟩
  intro k hk
  obtain ⟨φ,hφ,hSections,hContinuous,hHits⟩ := hFirst k hk
  refine ⟨φ,hφ,hSections,hContinuous,hHits,?_⟩
  intro j hj
  apply hAngles L ((le_max_left La Lq).trans ((le_max_right _ _).trans hReq)) degrees hNum p eQ eT hQ hInit.2.1
    hMatch hConc hOrdinary hSmall hRmix hTop j φ (by omega) (hCost _ _) Λ (tol 0) (Cz 0) (Mr 0) (A 0) (2*A 0) bound rateBound
  · intro x
    simpa only [←hj] using (hSections x x.2).2
  · simpa only [←hj] using hContinuous

set_option maxHeartbeats 2400000 in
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
    ∃ Rt>0,Rt<3*rn/4 ∧ Rt≤ap/64 ∧ ∃ CpTop≥(1:ℝ),∃ CgTop≥(1:ℝ),
    ∃ P : Arc,ReferenceData hStar K ap rn a u P ∧
    let CpNext := P.Cpair
    let CgNext := P.Cgrowth
    let Cgeo := P.Cgeometry
    let Ctail := P.Ccover
    let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax (by norm_num : (0:ℝ)≤2)
    let Rmix := f.choose
    let Cmix := f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose
    ∃ Gmix≥(1:ℝ),Rmix≤ap/64 ∧
    let CpD := fun i : Fin 2 => if i=0 then CpTop else CpNext
    let CgD := fun i : Fin 2 => if i=0 then CgTop else CgNext
    let CgLocal := fun i : Fin 2 => if i=0 then (0:ℝ) else Cgeo
    ∃ bound ≥ (1:ℝ), ∃ rateBound>0,
    ∃ Cz Mr ent A : Fin 2 → ℝ, (∀ i,1≤Cz i ∧ 0<Mr i ∧ 0<ent i ∧ 1≤A i) ∧
    ∀ tol : Fin 2 → ℝ,(∀ i,0<tol i ∧ tol i≤mStar/(32*(1+2*A i))) →
    ∀ target>0,∃ threshold>0,∀ Lrequest : ℝ,
    let Tplus := P.Tplus
    let Csched := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus ent
    ∃ L ≥ max Lbase Lrequest, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees ∧
    CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn CQ Cr ∧ AuxiliaryData q L sEnt u ∧
    (∀ n : ℕ,0<epsilon q L n ∧ epsilon q L n≤1 ∧ (min (mStar/16) 1)*epsilon q L n<hStar) ∧
    (∀ n N : ℕ,Csched*OriginalSectionSchedule.duration q L n N<1/4) ∧ EntrySmall q L B CQ threshold ∧ ∀ N : ℕ,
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
    Ready q L B δ rn ap c CQ Cfr hStar sEnt K threshold target u P N eQ p eT ∧
    OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rmix Cmix Gmix K N p u eT ∧
    ∀ k : Fin (N+1),(k:ℕ)+1=N →
      ∃ φ : ℝ → ℝ,QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ ∧
      (∀ x ∈ Icc psiMinus psiPlus,
        let ψ := x-φ 0-Real.pi/4
        let Ω := fun b : Fin 2 => if b=0 then (eQ p).vorticity else (eT ψ).vorticity
        let μ := fun b : Fin 2 => if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
        let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
        let V := schedule lambda (ent 0) cw hStar*(1+ell q L k)
        relative (μ 1) k 0 ψ φ=x ∧ Section q L δ rn c CQ Cfr sEnt Λ 0 (ent 0) V ψ 0 (tol 0) (Cz 0) (Mr 0)
          (A 0) (2*A 0) hStar bound rateBound N k Ω μ μ₀ u φ) ∧
      let D := fun (x:Icc psiMinus psiPlus)=>physicalDifference q L k
        (fun b:Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else
          TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ((x:ℝ)-φ 0-Real.pi/4))
      Continuous (fun x=>firstTime (D x) hStar) ∧ (∀ x,
        let T := firstTime (D x) hStar
        T∈Ioo (0:ℝ) 1 ∧ D x T=hStar ∧ (∀ t∈Ico (0:ℝ) T,D x t<hStar) ∧
          ∃ v : ℝ,HasDerivAt (D x) v T ∧ (lambda/4*hStar)/tau q L k≤v ∧ 0<v ∧
            ∀ᶠ z in 𝓝[>] T,hStar<D x z) ∧ ∀ j : ℕ,(k:ℕ)=j+1 →
        OriginalFirstArcAngles.Family q L B δ rn ap c CQ Cfr hStar sEnt K target Csched P N j u eQ p eT φ := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,P,hP,Gmix,hGmix,hRmix,
    bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,hSelect⟩ := exists_family_with_quiet hq hCfr hStarPos hStarMax hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,P,hP,Gmix,hGmix,hRmix,
    bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,?_⟩
  intro tol hTol target hTarget
  obtain ⟨threshold,hThreshold,hPick⟩ := hSelect tol hTol target hTarget
  refine ⟨threshold,hThreshold,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNum,_hQuiet,hRest⟩ := hPick Lrequest
  exact ⟨L,hL,hNum,hRest⟩

end EulerLean.Patch.CofinalMeasuredFirstReceiver
