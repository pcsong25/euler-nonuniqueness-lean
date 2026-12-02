import EulerLean.Patch.CofinalMaterialDonorWindows
import EulerLean.Patch.OriginalFirstReceiverCrossing
import EulerLean.Patch.OriginalPreparedTopDonorWindow

/-! The first positive crossing is obtained on every original shooting
angle and every positive cutoff. The remaining donor's constants may
be fixed from the same chosen source before requesting the scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalOriginalFirstReceiver
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedMaterialAuxiliaryComparison
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyMatchedLowerCoordinatePhaseC1
open QuietHierarchyEulerParameterFamily (Parameters)

open OriginalReceiverStoppedCharts MaterialReceiverSectionPhase OriginalFirstReceiverCrossing StoppedWeightedReceiverCrossing

/-- One source, one sufficiently late scale and its original families.
The first receiver crosses for the entire original phase interval.
No donor availability or crossing is an incoming hypothesis. -/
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
    ∀ CpNext CgNext Cgeo Ctail : ℝ,0≤CpNext → 1≤CgNext → 0≤Cgeo → Cgeo≤Ctail →
    let CpD := fun i : Fin 2 => if i=0 then CpTop else CpNext
    let CgD := fun i : Fin 2 => if i=0 then CgTop else CgNext
    let CgLocal := fun i : Fin 2 => if i=0 then (0:ℝ) else Cgeo
    ∃ bound ≥ (1:ℝ), ∃ rateBound>0,
    ∃ Cz Mr ent A : Fin 2 → ℝ, (∀ i,1≤Cz i ∧ 0<Mr i ∧ 0<ent i ∧ 1≤A i) ∧
    ∀ tol : Fin 2 → ℝ,(∀ i,0<tol i ∧ tol i≤mStar/(32*(1+2*A i))) →
    ∀ Tplus ≥ (0:ℝ), ∀ Lrequest : ℝ,
    let Csched := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus ent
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
    ∀ k : Fin (N+1),(k:ℕ)+1=N →
      ∃ φ : ℝ → ℝ,QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ ∧
      ∀ x ∈ Icc psiMinus psiPlus,
        let ψ := x-φ 0-Real.pi/4
        let Ω := fun b : Fin 2 => if b=0 then (eQ p).vorticity else (eT ψ).vorticity
        let μ := fun b : Fin 2 => if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
        let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
        let V := schedule lambda (ent 0) cw hStar*(1+ell q L k)
        relative (μ 1) k 0 ψ φ=x ∧ Section q L δ rn c CQ Cfr sEnt Λ 0 (ent 0) V ψ 0 (tol 0) (Cz 0) (Mr 0)
          (A 0) (2*A 0) hStar bound rateBound N k Ω μ μ₀ u φ := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,hFamily⟩ :=
    CofinalMaterialDonorWindows.exists_family_with_quiet hq hCfr hStarPos hStarMax hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
  have ranges : OriginalDonorScaleChoice.Admissible q rn ap δ := ⟨hq,hrn,hap,hapmax,hrnmax,hδ,hδmax⟩
  obtain ⟨Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,hTop⟩ :=
    OriginalPreparedTopDonorWindow.exists_later (B:=B) ranges (hScaleK ranges) ha u hSource
  refine ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,?_⟩
  intro CpNext CgNext Cgeo Ctail hp hg hGeo hTail
  let CpD := fun i : Fin 2 => if i=0 then CpTop else CpNext
  let CgD := fun i : Fin 2 => if i=0 then CgTop else CgNext
  let CgLocal := fun i : Fin 2 => if i=0 then (0:ℝ) else Cgeo
  have hCpD (i : Fin 2) : 0≤CpD i := by by_cases hi : i=0 <;> simp [CpD,hi,zero_le_one.trans hCpTop,hp]
  have hCgD (i : Fin 2) : 1≤CgD i := by by_cases hi : i=0 <;> simp [CgD,hi,hCgTop,hg]
  have hCgLocal (i : Fin 2) : 0≤CgLocal i ∧ CgLocal i≤Ctail := by
    by_cases hi : i=0 <;> simp [CgLocal,hi,hGeo,hTail,hGeo.trans hTail]
  obtain ⟨bound,hBound,rateBound,hRate,hSelect⟩ := hFamily Ctail (hGeo.trans hTail)
  obtain ⟨Cz,Mr,ent,A,hData,hChoose⟩ := hSelect CpD CgD CgLocal hCpD hCgD hCgLocal
  refine ⟨bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,?_⟩
  intro tol hTol Tplus hArc Lrequest
  let C := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus ent
  have hC : 0≤C := OriginalReceiverSectionSchedule.coefficient_nonneg ((hData 0).2.2.1).le hArc
  obtain ⟨Lt,hLt,hTest⟩ := hTop Lrequest
  obtain ⟨L,hL,hNum,hQuiet,hWeighted,hAux,hMargin,hTime,hAll⟩ := hChoose tol hTol C hC Lt
  have hLtL := (le_max_right _ _).trans hL
  have hWidth := hNum.2.2.2.2.2.2.2.2.2.1
  refine ⟨L,max_le ((le_max_left _ _).trans hL) (hLt.trans hLtL),hNum,hQuiet,hWeighted,hAux,hMargin,hTime,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,eT,hInit,hMatch,hMean,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hBoth⟩ := hAll N
  refine ⟨eQ,p,hQ,eT,hInit,hMatch,hMean,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hBoth,?_⟩
  intro k hk
  have hηN := (hNum.2.2.1 N)
  have hηsq : (eta q L N)^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hηN.2.2.le) (by linarith only [hηN.1] : 0≤1+eta q L N)]
  obtain ⟨hεk,hε₁,hSmall⟩ := hMargin k
  apply OriginalFirstReceiverCrossing.on_initial_angles (K:=K) (Λ:=Λ) (Ctail:=Ctail) (c:=c) (Cfr:=Cfr)
    (sEnt:=sEnt) (bound:=bound) (rateBound:=rateBound) (Mr:=Mr 0) (A:=A 0) (Rp:=Rt) (Cp:=CpTop) (Cg:=CgTop) (Cgeo:=0)
    (Tplus:=Tplus) (entrance:=ent) p u eQ eT hQ hInit.2.1 hMatch hMean hq hNum.1 hWidth
    hRt hRtrn hRtap hStarPos ((hData 0).2.2.1).le hArc (hData 0).1 (hTol 0).2 k hk hεk hε₁ hSmall hηsq (hBoth 0) (hTime k N)
  intro ψ T hT hT1
  exact hTest L hLtL hWidth p hInit.2.1 ψ T hT hT1 k hk CQ 0 Ctail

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
    ∀ CpNext CgNext Cgeo Ctail : ℝ,0≤CpNext → 1≤CgNext → 0≤Cgeo → Cgeo≤Ctail →
    let CpD := fun i : Fin 2 => if i=0 then CpTop else CpNext
    let CgD := fun i : Fin 2 => if i=0 then CgTop else CgNext
    let CgLocal := fun i : Fin 2 => if i=0 then (0:ℝ) else Cgeo
    ∃ bound ≥ (1:ℝ), ∃ rateBound>0,
    ∃ Cz Mr ent A : Fin 2 → ℝ, (∀ i,1≤Cz i ∧ 0<Mr i ∧ 0<ent i ∧ 1≤A i) ∧
    ∀ tol : Fin 2 → ℝ,(∀ i,0<tol i ∧ tol i≤mStar/(32*(1+2*A i))) →
    ∀ Tplus ≥ (0:ℝ), ∀ Lrequest : ℝ,
    let Csched := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus ent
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
      c Cfr sEnt bound rateBound (Cz i) (Mr i) (ent i) (A i) (2*A i) hStar (tol i) N p u eQ eT) ∧
    ∀ k : Fin (N+1),(k:ℕ)+1=N →
      ∃ φ : ℝ → ℝ,QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ ∧
      ∀ x ∈ Icc psiMinus psiPlus,
        let ψ := x-φ 0-Real.pi/4
        let Ω := fun b : Fin 2 => if b=0 then (eQ p).vorticity else (eT ψ).vorticity
        let μ := fun b : Fin 2 => if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
        let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
        let V := schedule lambda (ent 0) cw hStar*(1+ell q L k)
        relative (μ 1) k 0 ψ φ=x ∧ Section q L δ rn c CQ Cfr sEnt Λ 0 (ent 0) V ψ 0 (tol 0) (Cz 0) (Mr 0)
          (A 0) (2*A 0) hStar bound rateBound N k Ω μ μ₀ u φ := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,hFamily⟩ := exists_family_with_quiet hq hCfr hStarPos hStarMax hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,?_⟩
  intro CpNext CgNext Cgeo Ctail hCp hCg hGeo hTail
  obtain ⟨bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,hPick⟩ := hFamily CpNext CgNext Cgeo Ctail hCp hCg hGeo hTail
  refine ⟨bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,?_⟩
  intro tol hTol Tplus hPlus Lrequest
  obtain ⟨L,hL,hNum,_hQuiet,hRest⟩ := hPick tol hTol Tplus hPlus Lrequest
  exact ⟨L,hL,hNum,hRest⟩

end EulerLean.Patch.CofinalOriginalFirstReceiver
