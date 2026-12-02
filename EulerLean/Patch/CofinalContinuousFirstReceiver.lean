import EulerLean.Patch.CofinalOriginalFirstReceiver
import EulerLean.Patch.OriginalSectionTimeContinuity

/-! The first positive level on the original shooting interval has a
continuous physical hitting time. The same material section furnishes
its positive derivative and all previously obtained stopped bounds. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalContinuousFirstReceiver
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

/-- Continuity of the canonical first physical hitting time for every
angle and positive cutoff. The same scale, families, signed section and
all earlier material estimates remain available together. -/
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
      Continuous (fun x=>firstTime (D x) hStar) ∧ ∀ x,
        let T := firstTime (D x) hStar
        T∈Ioo (0:ℝ) 1 ∧ D x T=hStar ∧ (∀ t∈Ico (0:ℝ) T,D x t<hStar) ∧
          ∃ v : ℝ,HasDerivAt (D x) v T ∧ (lambda/4*hStar)/tau q L k≤v ∧ 0<v ∧
            ∀ᶠ z in 𝓝[>] T,hStar<D x z := by
  obtain ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,hFamily⟩ :=
    CofinalOriginalFirstReceiver.exists_family_with_quiet hq hCfr hStarPos hStarMax hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
  have ranges : OriginalDonorScaleChoice.Admissible q rn ap δ := ⟨hq,hrn,hap,hapmax,hrnmax,hδ,hδmax⟩
  obtain ⟨Raux,_,_,_,Caux,_,Gaux,_,hTop⟩ :=
    OriginalPreparedTopDonorWindow.exists_later (B:=B) ranges (hScaleK ranges) ha u hSource
  obtain ⟨Lf,hFaces⟩ := eventually_atTop.1 (OriginalSectionTimeContinuity.eventually_continuous
    (X:=Icc psiMinus psiPlus) (B:=B) hq hδ hδmax hrn hrnmax hap hapmax hCQ hStarPos u)
  refine ⟨CQ,hCQ,η₀,hη,Rp,hRp,hRrn,hRap,Cp,hCp,Cstar,hCstar,K,hK,a,ha,u,C₀,hC₀,hSource,hScaleK,
    Λ,hΛ,sEnt,hEnt,Cr,hCr,Cb,hCb,Rt,hRt,hRtrn,hRtap,CpTop,hCpTop,CgTop,hCgTop,?_⟩
  intro CpNext CgNext Cgeo Ctail hp hg hGeo hTail
  obtain ⟨bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,hPick⟩ := hFamily CpNext CgNext Cgeo Ctail hp hg hGeo hTail
  refine ⟨bound,hBound,rateBound,hRate,Cz,Mr,ent,A,hData,?_⟩
  intro tol hTol Tplus hArc Lreq
  obtain ⟨Lt,hLt,hAvail⟩ := hTop (max Lf Lreq)
  obtain ⟨L,hL,hNum,hQuiet,hWeighted,hAux,hMargin,hSchedule,hFull⟩ := hPick tol hTol Tplus hArc Lt
  have hLtL := (le_max_right _ _).trans hL
  have hLf : Lf≤L := (le_max_left _ _).trans (hLt.trans hLtL)
  refine ⟨L,max_le ((le_max_left _ _).trans hL) ((le_max_right _ _).trans (hLt.trans hLtL)),
    hNum,hQuiet,hWeighted,hAux,hMargin,hSchedule,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,eT,hInit,hMatch,hMean,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hBoth,hFirst⟩ := hFull N
  refine ⟨eQ,p,hQ,eT,hInit,hMatch,hMean,hLine,hAlign,hComp,hConc,hStable,hOffset,hBudget,hBoth,?_⟩
  intro k hk
  obtain ⟨φ,hφ,hSections⟩ := hFirst k hk
  refine ⟨φ,hφ,hSections,?_⟩
  let angle := fun x:Icc psiMinus psiPlus=>(x:ℝ)-φ 0-Real.pi/4
  have hAngle : Continuous angle := (continuous_subtype_val.sub continuous_const).sub continuous_const
  have hkN : (k:ℕ)<N := by omega
  let τ := tau q L k
  have hτ : 0<τ := tau_pos q L k
  let V := schedule lambda (ent 0) cw hStar*(1+ell q L k)
  let C := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus ent
  have hPast : (0:ℝ)≤C*OriginalSectionSchedule.duration q L ((k:ℕ)+1) N := by rw [hk,OriginalSectionSchedule.top,mul_zero]
  have hDeadline := (OriginalReceiverSectionSchedule.from_previous_section
    (lam:=lambda) (c:=cw) (hStar:=hStar) 0 hq hNum.1 hkN ((hData 0).2.2.1).le hArc hPast (hSchedule k N)).1
  apply hFaces L hLf degrees hNum p eQ eT hQ hInit.2.1 hMatch angle hAngle k hkN
  intro x
  obtain ⟨v,hv,hD,hW,hI,hBefore,_,_,_⟩ := (hSections x x.property).2
  let T := time 0 τ v
  have hPos : 0<T := by
    change 0<0+τ*v
    exact (zero_add (τ*v)).symm ▸ mul_pos hτ ((hData 0).2.2.1.trans hv.1)
  have hT : T<1 := (add_lt_add_of_le_of_lt (le_refl (0:ℝ)) (mul_lt_mul_of_pos_left hv.2 hτ)).trans hDeadline
  have hDonor := hAvail L hLtL hNum.2.2.2.2.2.2.2.2.2.1 p hInit.2.1 (angle x) T hPos hT.le k hk CQ 0 0 hW
  refine ⟨T,⟨hPos,hT⟩,hD,fun t ht=>(le_abs_self _).trans_lt (hBefore t ht),hW,hI T ⟨hPos.le,le_rfl⟩,?_⟩
  intro t ht j hj hkj
  have hStage := hDonor.2.2.2.2 t ht j hj hkj
  exact Or.inr hStage.2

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
      Continuous (fun x=>firstTime (D x) hStar) ∧ ∀ x,
        let T := firstTime (D x) hStar
        T∈Ioo (0:ℝ) 1 ∧ D x T=hStar ∧ (∀ t∈Ico (0:ℝ) T,D x t<hStar) ∧
          ∃ v : ℝ,HasDerivAt (D x) v T ∧ (lambda/4*hStar)/tau q L k≤v ∧ 0<v ∧
            ∀ᶠ z in 𝓝[>] T,hStar<D x z := by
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

end EulerLean.Patch.CofinalContinuousFirstReceiver
