import EulerLean.Patch.OriginalReceiverMeasuredTime

/-! The real first positive section clock for every receiver n<N,
including zero, with the genuine signed Section and arbitrary inherited
allowance. No positive-index ArcData facade or outgoing crossing is input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceReceiverSignedSectionClock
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




private theorem section_first_time
    {q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound:ℝ}
    {N n:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ}
    {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ} {μ₀:ℕ→Fin 4→Plane→ℝ}
    {u:ℝ→VortexState} {φQ:ℝ→ℝ}
    (hte:0≤te) (hEnt:0≤ent) (hDeadline:time te (tau q L n) V≤1)
    (hBefore:∀t∈Ico (0:ℝ) te,physicalDifference q L n μ t<hStar)
    (hSection:Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar
      bound rateBound N n Ω μ μ₀ u φQ):
    ∃v∈Ioo ent V,
      let T:=time te (tau q L n) v
      T=firstTime (physicalDifference q L n μ) hStar ∧
      physicalDifference q L n μ T=hStar ∧
      (∀t∈Icc (0:ℝ) T,region q L δ rn C n (Ω 1) (μ 1) μ₀ Weak t) ∧
      (∀s∈Icc (0:ℝ) v,|physicalDifference q L n μ (time te (tau q L n) s)|≤hStar) ∧
      CurrentConcentrationData q L δ rn c C Cfr hStar sEnt te v n Ω μ ∧
      ∃(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ),
        ClosedParameterData q L T n μ Φ ∧
        ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) ∧
        (∀s∈Icc (0:ℝ) v,‖(positionRatio q L n)⁻¹ •
          (actualDifference q L te n μ Φ s).2.2‖≤1/2) ∧
        SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te v bound rateBound n μ Φ G ∧
        Prefix q L Λ te v θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G:=by
  obtain ⟨v,hv,hCross,hW,_,hEarlier,hAbs,hCur,Φ,G,hClosed,hCoarse,hUnit,hAux,hPrefix⟩:=hSection
  have hτ:=tau_pos q L n
  have hv0:0<v:=hEnt.trans_lt hv.1
  have hT0:0≤time te (tau q L n) v:=add_nonneg hte (mul_nonneg hτ.le hv0.le)
  have hT1:time te (tau q L n) v≤1:=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2.le hτ.le)).trans hDeadline
  have hFirst:firstTime (physicalDifference q L n μ) hStar=time te (tau q L n) v:=by
    apply firstTime_eq ⟨hT0,hT1⟩ hCross
    intro t ht
    by_cases h:t<te
    · exact hBefore t ⟨ht.1,h⟩
    · exact (abs_lt.mp (hEarlier t ⟨le_of_not_gt h,ht.2⟩)).2
  exact ⟨v,hv,hFirst.symm,hCross,hW,fun s hs=>(hAbs s hs).2,
    hCur,Φ,G,hClosed,hCoarse,hUnit,hAux,hPrefix⟩

private theorem unstable_open {q L te S T hStar quiet:ℝ} {n:ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (hTau:0<tau q L n) (hEnd:time te (tau q L n) S=T)
    (hStarMax:hStar≤1/32) (hQuiet:quiet<1/32)
    (hQ:∀t∈Icc (0:ℝ) T,|unstable q L n (μ 0) t|≤quiet)
    (hPre:∀t∈Icc (0:ℝ) te,|physicalDifference q L n μ t|≤hStar/2)
    (hSigned:∀s∈Icc (0:ℝ) S,|physicalDifference q L n μ (time te (tau q L n) s)|≤hStar)
    (hh:0≤hStar):
    ∀t∈Icc (0:ℝ) T,|unstable q L n (μ 1) t|<1/16:=by
  intro t ht
  have hD:|physicalDifference q L n μ t|≤hStar:=by
    by_cases h:t≤te
    · exact (hPre t ⟨ht.1,h⟩).trans (half_le_self hh)
    · let s:=(t-te)/tau q L n
      have hs:s∈Icc (0:ℝ) S:=⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hTau.le,
        (div_le_iff₀ hTau).2 (by dsimp only [time] at hEnd;linarith only [ht.2,hEnd])⟩
      have he:time te (tau q L n) s=t:=by dsimp only [time,s];field_simp [hTau.ne'];ring
      exact he ▸ hSigned s hs
  have he:unstable q L n (μ 1) t=physicalDifference q L n μ t+unstable q L n (μ 0) t:=by
    unfold physicalDifference
    ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add hD (hQ t ht))).trans_lt (by linarith only [hStarMax,hQuiet])


/-- Actual first-hit amplitude and source clock, with original physical geometry
and every inherited/5.22 price explicit. This applies literally at n=0. -/
theorem on_original_section
    {q B δ rn C ε η A Mr hStar C₀ err Csched errClock errQ ap Cgeo Λ J Cg τStar Cphase Cres Centry entryTol:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err)
    (hStarMax:hStar≤1/32) (hErrClock:0<errClock) (hErrQ:0<errQ)
    (hEntryTol:0≤entryTol):
    ∀ᶠL:ℝ in atTop,∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀{K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo C Λ J Cg τStar Cphase Cres Centry Csched entryTol N p u eQ eT→
    ∀(ψ:ℝ)(n:ℕ),n<N→
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    ∀(te ent V θ ζ tol Cz Cboot bound rateBound c Cfr sEnt:ℝ)(φQ:ℝ→ℝ),
    0≤te→0≤ent→time te τ V≤1→te/τ≤1→te/τ+V≤Csched*(1+ell q L n)→
    time te τ V≤Csched*(∑j∈Finset.Icc n N,tau q L j*(1+ell q L j))→
    te≤Csched*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j))→
    (0<te→CompactThrough q L Cgeo te (n+1) (μ 1))→
    (0<te→∀m,n+1≤m→m+1≤N→ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1))→
    let ta:=firstTime (physicalDifference q L n μ) hStar
    (∀t∈Icc (0:ℝ) ta,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t)))
      (fun _ t=>TransportedCanonicalReference.reference 1 (Ω 1) t+(R L j:Plane)) t≤δ*R L j)→
    (∀t∈Icc (0:ℝ) ta,∀j≤N,n<j→∀i l:Fin 4,l≠i→
      (ap/2)*d q L j≤‖centers (μ 1 j) i t-centers (μ 1 j) l t‖)→
    (∀t∈Icc (0:ℝ) ta,∀j≤N,n<j→SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))) (centers (μ 1 j)) t≤d q L j*(ap/64))→
    (∀t∈Icc (0:ℝ) te,|physicalDifference q L n μ t|≤hStar/2)→
    Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound
      N n Ω μ μ₀ u φQ→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cboot))→0≤tol→
    (∃x∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi)→
    let price:=entryTol+Cz*ζ+tol*(1+A)+err
    price≤ReceiverShootingPhaseInterval.mStar/2→
    ∃v∈Ioo ent V,time te τ v=ta ∧
      let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
      let amp:=(epsilon q L n)⁻¹*hStar*weight rate v
      0<amp ∧ |amp-H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ)|≤price ∧
      |time te τ v/τ-
        (te/τ+ell q L n/lambda+
          (Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda-
            Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)|≤
        errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price+errQ:=by
  have hStar16:hStar≤1/16:=by linarith only [hStarMax]
  filter_upwards [OriginalReceiverLogCoefficient.at_original_crossing_with_entry
    (B:=B) (ε:=ε) (η:=η) (Csched:=Csched) (ap:=ap)
    (Cgeo:=Cgeo) (Λ:=Λ) (J:=J) (Cg:=Cg) (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres) (Centry:=Centry)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hErr hStar16 hErrClock hEntryTol hErrQ,
    ReferenceBox.eventually_all_small (B:=|B|) (ε:=1/32) hq (abs_nonneg B) (by norm_num)] with L hFinite hWidth
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource hEstimate ψ n hn
  dsimp only
  intro te ent V θ ζ tol Cz Cboot bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hScheduleT hScheduleE hCompact hDeep hMacroAt hGapAt hHighAt hPre hSection hζ hTol hTol0 hPhase hSmall
  let τ:=tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let ta:=firstTime (physicalDifference q L n μ) hStar
  have hBefore:∀t∈Ico (0:ℝ) te,physicalDifference q L n μ t<hStar:=by
    intro t ht
    exact (le_abs_self _).trans_lt ((hPre t ⟨ht.1,ht.2.le⟩).trans_lt (half_lt_self hh))
  obtain ⟨v,hv,hTime,hCross,hWeak,hAbs,hCur,Φ,G,hClosed,hCoarse,hUnit,hAux,hPrefix⟩:=
    section_first_time hte hEnt hDeadline hBefore hSection
  let T:=time te τ v
  have hT:0<T:=lt_add_of_le_of_pos hte (mul_pos (tau_pos q L n) (hEnt.trans_lt hv.1))
  have hT1:T≤1:=(add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2.le (tau_pos q L n).le)).trans hDeadline
  have hTta:T=ta:=hTime
  have hMacroT:∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t)))
      (fun _ t=>TransportedCanonicalReference.reference 1 (Ω 1) t+(R L j:Plane)) t≤δ*R L j:=by
    rw [hTta]
    exact hMacroAt
  have hLow (t:ℝ)(ht:t∈Icc (0:ℝ) T):=hWeak t ht (Fin.last n)
  have hChart:∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox:=
    fun t ht=>(hLow t ht).2.2.2
  have hCore:=fun t ht=>(hLow t ht).1
  have hVar:=fun t ht=>(hLow t ht).2.2.1
  let nf:Fin (N+1):=⟨n,Nat.lt_succ_of_lt hn⟩
  have hShapes:=ActualReceiverShapeBounds.on_original_history hq hδ hδmax hrn hrnmax hC hT hT1
    degrees hNum hQuiet hTag hLower ψ nf hn hMacroT hChart hCore hVar
  have hOpen:=unstable_open μ (tau_pos q L n) (show time te (tau q L n) v=T from rfl)
    hStarMax (hWidth.2 n) (fun t ht=>(hShapes.2.2 t ht).2.2) hPre hAbs hh.le
  have hMatCross:MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n)) v=hStar:=by
    have hTBox:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 1) (hChart T ⟨hT.le,le_rfl⟩)
    have hQBox:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 0)
      (interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 T ⟨hT.le,hT1⟩ nf).1)
    change (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 0) n (Φ (Fin.last n) 0) T).1=
      ActualReceiverShapeBounds.state q L n (μ 0) T at hQBox
    dsimp only [MaterialReceiverExpandingEquation.difference]
    rw [hTBox,hQBox]
    exact hCross
  have hHorizon:T/τ≤te/τ+V:=by
    dsimp only [T,time]
    rw [add_div,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
    exact add_le_add le_rfl hv.2.le
  have hScheduleTc:T≤Csched*(∑j∈Finset.Icc n N,tau q L j*(1+ell q L j)):=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2.le (tau_pos q L n).le)).trans hScheduleT
  have hLowAll (t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:ℕ)(hj:j≤n):=hWeak t ht ⟨j,Nat.lt_succ_of_le hj⟩
  have hBoxAll:=fun t ht j hj=>(hLowAll t ht j hj).2.2.2
  have hCoreAll (t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:ℕ)(hj:j≤n):
      SourceSupportRadiusContinuity.rawRadius (μ₀ j)
        (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))) (centers (μ 1 j)) t≤d q L j*rn:=
    (hLowAll t ht j hj).1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)
  have hGap (t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:ℕ)(hj:j≤N)(hnj:n<j)(i l:Fin 4)(hil:l≠i):
      (ap/2)*d q L j≤‖centers (μ 1 j) i t-centers (μ 1 j) l t‖:=
    hGapAt t ⟨ht.1,ht.2.trans hTime.le⟩ j hj hnj i l hil
  have hHigh (t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:ℕ)(hj:j≤N)(hnj:n<j):
      SourceSupportRadiusContinuity.rawRadius (μ₀ j)
        (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))) (centers (μ 1 j)) t≤d q L j*(ap/64):=
    hHighAt t ⟨ht.1,ht.2.trans hTime.le⟩ j hj hnj
  obtain ⟨hAmp,hModel,_,hClock⟩:=hFinite hT hT1 degrees hNum hQuiet hTag hLower
    ha₀ hSource hEstimate ψ nf hn hMacroT hChart hCore hVar hOpen (te/τ+V) hHorizon hSchedule
    te v hte (hEnt.trans_lt hv.1).le le_rfl hAge
    hScheduleTc hScheduleE hBoxAll hCoreAll hGap hHigh hCompact hDeep φQ Φ G hPrefix hζ hTol hTol0 hMatCross hPhase hSmall
  refine ⟨v,hv,hTime,hAmp,hModel,?_⟩
  convert hClock using 1
  congr 1
  dsimp only [time]
  field_simp [(tau_pos q L n).ne',lambda_pos.ne']
  ring

/-- Literal numerical allowance reused from the checked timing budget. -/
private theorem exists_accuracy_budget {A Cboot Ctime Cstate accuracy:ℝ}
    (hA:0≤A) (hBoot:0≤Cboot) (hCtime:0≤Ctime) (hCstate:0<Cstate) (hAccuracy:0<accuracy):
    ∃σ>0,σ≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cboot)) ∧
      σ*(3+A)≤ReceiverShootingPhaseInterval.mStar/32 ∧
      σ+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(σ+σ*(1+A)+σ)+σ+
        Ctime*σ/(4*Cstate)≤accuracy:=by
  let m:=ReceiverShootingPhaseInterval.mStar
  let c:=2/(lambda*m)
  let D:=2+c*(3+A)+Ctime/(4*Cstate)
  have hm:0<m:=ReceiverShootingPhaseInterval.properties.1
  have hc:0≤c:=div_nonneg (by norm_num) (mul_pos lambda_pos hm).le
  have ha:0<3+A:=by linarith only [hA]
  have hb:0<1+Cboot:=by linarith only [hBoot]
  have hd:0<4*Cstate:=mul_pos (by norm_num) hCstate
  have hD:0<D:=by dsimp only [D];positivity
  let σ:=min (min (m/(32*(3+A))) (m/(32*(1+Cboot)))) (accuracy/D)
  have hσ:0<σ:=lt_min (lt_min (div_pos hm (mul_pos (by norm_num) ha))
    (div_pos hm (mul_pos (by norm_num) hb))) (div_pos hAccuracy hD)
  have hσa:σ≤m/(32*(3+A)):=(min_le_left _ _).trans (min_le_left _ _)
  have hσb:σ≤m/(32*(1+Cboot)):=(min_le_left _ _).trans (min_le_right _ _)
  have hσd:σ≤accuracy/D:=min_le_right _ _
  refine ⟨σ,hσ,hσb,?_,?_⟩
  · have hMul:σ*(32*(3+A))≤m:=(le_div_iff₀ (mul_pos (by norm_num) ha)).mp hσa
    change σ*(3+A)≤m/32
    nlinarith only [hMul]
  · have hMul:σ*D≤accuracy:=(le_div_iff₀ hD).mp hσd
    change σ+c*(σ+σ*(1+A)+σ)+σ+Ctime*σ/(4*Cstate)≤accuracy
    convert hMul using 1
    dsimp only [D]
    ring


/-- Arbitrary accuracy with fixed Cz and admissible ζ radius before accuracy
and the eventual scale, for every original receiver including zero. -/
theorem for_accuracy
    {q B δ rn C ε η A Mr hStar C₀ Csched ap Cgeo Λ J Cg τStar Cphase Cres Centry Cboot Cz accuracy:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀)
    (hStarMax:hStar≤1/32)
    (hBoot:0≤Cboot) (hCz:1≤Cz) (hAccuracy:0<accuracy):
    ∃σ>0,σ≤mStar/(32*(1+Cboot)) ∧
    ∀ᶠL:ℝ in atTop,∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀{K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo C Λ J Cg τStar Cphase Cres Centry Csched σ N p u eQ eT→
    ∀(ψ:ℝ)(n:ℕ),n<N→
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
    let ta:=firstTime (physicalDifference q L n μ) hStar
    (∀t∈Icc (0:ℝ) ta,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t)))
      (fun _ t=>TransportedCanonicalReference.reference 1 (Ω 1) t+(R L j:Plane)) t≤δ*R L j)→
    (∀t∈Icc (0:ℝ) ta,∀j≤N,n<j→∀i l:Fin 4,l≠i→
      (ap/2)*d q L j≤‖centers (μ 1 j) i t-centers (μ 1 j) l t‖)→
    (∀t∈Icc (0:ℝ) ta,∀j≤N,n<j→SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))) (centers (μ 1 j)) t≤d q L j*(ap/64))→
    (∀t∈Icc (0:ℝ) te,|physicalDifference q L n μ t|≤hStar/2)→
    Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound
      N n Ω μ μ₀ u φQ→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    0≤tol→tol≤σ→
    (∃x∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi)→
    let price:=σ+Cz*ζ+tol*(1+A)+σ

    ∃v∈Ioo ent V,time te τ v=ta ∧
      let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
      let amp:=(epsilon q L n)⁻¹*hStar*weight rate v
      0<amp ∧ |amp-H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ)|≤price ∧
      |time te τ v/τ-
        (te/τ+ell q L n/lambda+
          (Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda-
            Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)|≤
        (2/(lambda*ReceiverShootingPhaseInterval.mStar))*(Cz*ζ)+accuracy :=by
  obtain ⟨σ,hσ,hσTol,hσSmall,hPaid⟩:=exists_accuracy_budget (Ctime:=0) (Cstate:=1)
    hA hBoot le_rfl zero_lt_one hAccuracy
  simp only [zero_mul,zero_div,add_zero] at hPaid
  refine ⟨σ,hσ,hσTol,?_⟩
  filter_upwards [on_original_section (B:=B) (ε:=ε) (η:=η) (Csched:=Csched) (ap:=ap)
    (Cgeo:=Cgeo) (Λ:=Λ) (J:=J) (Cg:=Cg) (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres) (Centry:=Centry)
    (entryTol:=σ) (err:=σ) (errClock:=σ) (errQ:=σ)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hσ hStarMax hσ hσ hσ.le] with L hClock
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource hEstimate ψ n hn
  dsimp only
  intro te ent V θ ζ tol bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hScheduleT hScheduleE hCompact hDeep hMacroAt hGapAt hHighAt hPre hSection hζ hTol0 hTolσ hPhase
  have hm:=ReceiverShootingPhaseInterval.properties.1
  have hCzPos:0<Cz:=zero_lt_one.trans_le hCz
  have hZ:Cz*ζ≤mStar/32:=by
    have hz:= (le_div_iff₀ (show 0<32*Cz by positivity)).mp hζ
    nlinarith only [hz]
  have hExtra:σ+tol*(1+A)+σ≤σ*(3+A):=by
    have ht:=mul_le_mul_of_nonneg_right hTolσ (show 0≤1+A by linarith only [hA])
    nlinarith only [ht]
  have hSmall:σ+Cz*ζ+tol*(1+A)+σ≤mStar/2:=by
    linarith only [hExtra,hσSmall,hZ,hm]
  obtain ⟨v,hv,hTime,hAmp,hModel,hTimeBound⟩:=hClock degrees hNum hQuiet hTag hLower
    ha₀ hSource hEstimate ψ n hn te ent V θ ζ tol Cz Cboot bound rateBound c Cfr sEnt φQ
    hte hEnt hDeadline hAge hSchedule hScheduleT hScheduleE hCompact hDeep hMacroAt hGapAt hHighAt
    hPre hSection hζ (hTolσ.trans hσTol) hTol0 hPhase hSmall
  refine ⟨v,hv,hTime,hAmp,hModel,hTimeBound.trans ?_⟩
  have hCoeff:0≤2/(lambda*mStar):=div_nonneg (by norm_num) (mul_pos lambda_pos hm).le
  have hMul:=mul_le_mul_of_nonneg_left hExtra hCoeff
  calc
    _=(2/(lambda*mStar))*(Cz*ζ)+(σ+(2/(lambda*mStar))*(σ+tol*(1+A)+σ)+σ):=by ring
    _≤_:=add_le_add le_rfl (by nlinarith only [hMul,hPaid])

end EulerLean.Patch.SourceReceiverSignedSectionClock
