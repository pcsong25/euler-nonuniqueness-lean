import EulerLean.Patch.SourceReceiverOriginalArc
import EulerLean.Patch.SourceReceiverSignedSectionClock
import EulerLean.Patch.OriginalMeasuredPhaseInputs

/-! Actual all-index source outgoing time law from original Sections.
The inherited accuracy is genuine, the incoming reference remains fixed,
and ordinary future arc guards are retained explicitly. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceReceiverOutgoingTime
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

/-- The source clock at the actual measured outgoing section, for EVERY
receiver including zero. Genuine Section/current concentration supplies the
arc entry; no desired clock or outgoing ArcData is assumed. -/
theorem exists_accuracy
    {q B δ rn C ε η A Mr hStar C₀ Csched ap Cgeo Λ J Cg τStar Cphase Cres Centry Cboot Cz
      a Rout cGap θref:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hStarMax:hStar≤1/32)
    (hBoot:0≤Cboot) (hCz:1≤Cz) (ha:a<0) (hcGap:0<cGap)
    (uRef:ℝ→VortexState) (hu:∀t∈Ioi a,HasDerivAt uRef (isolatedField (uRef t)) t)
    (hfree:∀t∈Ioi a,uRef t∈Vortex.collisionFree)
    (hAref:Intrinsic.A (uRef 0).1 (uRef 0).2=1) (hVref:ActualSaddle.V (uRef 0).1 (uRef 0).2=0)
    (hUref:0<ActualSaddle.U (uRef 0).1 (uRef 0).2) (hCref:0<Intrinsic.C (uRef 0).1 (uRef 0).2)
    (hRout:Intrinsic.R (uRef 0).1 (uRef 0).2<Rout)
    (hu0:uRef 0=Reconstruction.fromSaddle 1 hStar 0 θref):
    ∃Ta>0,Intrinsic.R (uRef Ta).1 (uRef Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (uRef t).1 (uRef t).2=Rout→t=Ta) ∧
    ∃Tplus>Ta,∃b>0,b<Ta ∧ Ta+b<Tplus ∧
    ∀accuracy>0,∃σ>0,σ≤mStar/(32*(1+Cboot)) ∧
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
    ta+τ*Tplus≤1→
    (∀t∈Icc (0:ℝ) (ta+τ*Tplus),∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j)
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
    (∀t∈Ioo ta (ta+τ*Tplus),∀j∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐx∂(volume:Measure Plane),μ 1 j l t x≠0→∀i∈Finset.univ.erase l,∀ᵐy∂(volume:Measure Plane),
        μ 1 j i t y≠0→cGap*d q L j≤‖x-y‖)→
    ∃v∈Ioo ent V,time te τ v=ta ∧
    ∃Φ:ℝ→ℝ,
      (∀t∈Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
        ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),(Φ t,offset q L n (μ 1) t))) ∧
      let ν:=SourceNormalizationExteriorC1.components ta τ (d q L n) (μ 1 n)
      let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
      let ref:=SourceArcCenteredReference.reference (Circle.exp (Φ ta-θref)) uRef
      ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=Rout ∧
        (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Yc s)=Rout→s=sout) ∧
        |sout-Ta|≤accuracy/2 ∧ ‖Yc sout-ref Ta‖≤accuracy/2 ∧
        let tout:=time ta τ sout
        tout∈Ioo ta (ta+τ*Tplus) ∧
        SourceSectionRadius.radius (fun i=>TransportMoment.centroid (μ 1 n i) tout)=(d q L n)^2*Rout ∧
        (∃g:ℝ,HasDerivAt (fun t=>SourceSectionRadius.radius
          (fun i=>TransportMoment.centroid (μ 1 n i) t)) g tout ∧0<g) ∧
        (∀t∈Icc ta (ta+τ*(Ta+b)),SourceSectionRadius.radius
          (fun i=>TransportMoment.centroid (μ 1 n i) t)=(d q L n)^2*Rout→t=tout) ∧
        |tout/τ-(te/τ+ell q L n/lambda+
          ((Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda+Ta)-
            Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)|≤
          (2/(lambda*mStar))*(Cz*ζ)+accuracy :=by
  have hStar16:|hStar|≤1/16:=by rw [abs_of_pos hh];linarith only [hStarMax]
  obtain ⟨Ta,hTa,hRefRoot,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δarc,hδarc,cstar,hcstar,hcmax,Cstar,hCstar,hGeom,η₀,hη₀,hη01,CArc,hCArc,
    Cmatch,hCmatch,Ctime,hCtime,Cstate,hCstate,hArc⟩:=
    SourceReceiverOriginalArc.exists_accuracy (B:=B) hq ha hC hcGap hδ hδmax hrn hrnmax
      uRef hu hfree hAref hVref hUref hCref hRout hStar16 hu0
  refine ⟨Ta,hTa,hRefRoot,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,?_⟩
  intro accuracy hAccuracy
  have hHalf:0<accuracy/2:=by positivity
  obtain ⟨σ,hσ,hσMax,hClock⟩:=SourceReceiverSignedSectionClock.for_accuracy
    (B:=B) (ε:=ε) (η:=η) (A:=A) (Mr:=Mr) (C₀:=C₀) (Csched:=Csched) (ap:=ap)
    (Cgeo:=Cgeo) (Λ:=Λ) (J:=J) (Cg:=Cg) (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres)
    (Centry:=Centry) (Cboot:=Cboot) (Cz:=Cz)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hStarMax hBoot hCz hHalf
  refine ⟨σ,hσ,hσMax,?_⟩
  filter_upwards [hClock,hArc (accuracy/2) hHalf] with L hClockL hArcL
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource hEstimate ψ n hn
  dsimp only
  intro te ent V θ ζ tol bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hScheduleT hScheduleE hCompact hDeep hEndFuture hMacro hGapAt hHighAt hPre hSection hζ hTol0 hTolσ hPhase hSame
  let τ:=tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let ta:=firstTime (physicalDifference q L n μ) hStar
  have hTp:0<Tplus:=hTa.trans hTaTp
  have htaH:ta≤ta+τ*Tplus:=le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hTp.le)
  have hMacroAt:=fun t (ht:t∈Icc (0:ℝ) ta)=>hMacro t ⟨ht.1,ht.2.trans htaH⟩
  obtain ⟨v,hv,hTime,_,_,hClockBound⟩:=hClockL degrees hNum hQuiet hTag hLower ha₀ hSource hEstimate
    ψ n hn te ent V θ ζ tol bound rateBound c Cfr sEnt φQ
    hte hEnt hDeadline hAge hSchedule hScheduleT hScheduleE hCompact hDeep hMacroAt hGapAt hHighAt
    hPre hSection hζ hTol0 hTolσ hPhase
  have hBefore:∀t∈Ico (0:ℝ) te,physicalDifference q L n μ t<hStar:=by
    intro t ht
    exact (le_abs_self _).trans_lt ((hPre t ⟨ht.1,ht.2.le⟩).trans_lt (half_lt_self hh))
  obtain ⟨v0,hv0,hTime0,hCross,hWeak,_,hCur,Φmat,G,hClosed,hCoarse,hUnit,hAux,hPrefix⟩:=
    section_first_time hte hEnt hDeadline hBefore hSection
  have hTime0' : time te τ v0=ta:=hTime0
  have hta:0<ta:=hTime0' ▸ (lt_add_of_le_of_pos hte
    (mul_pos (tau_pos q L n) (hEnt.trans_lt hv0.1)))
  have hCrossAt:physicalDifference q L n μ ta=hStar:=by
    rw [←hTime0']
    exact hCross
  have hSelf (t:ℝ)(ht:t∈Icc (0:ℝ) ta):=hWeak t (by rwa [hTime0']) (Fin.last n)
  obtain ⟨Φ,hΦ,hInherited,hEntry,hBI,hBdd,hBudget,hCon,hTube,sout,hsout,hRoot,hJet,hUnique,
    hNear,hState,hNearPaid,hStatePaid,hPhysical,hPhysRoot,hPhysJet,hPhysUnique,hPhysicalTime⟩:=
    hArcL (tcur:=te) (Scur:=v0) (ta:=ta) degrees hNum eQ p u eT hQuiet hTag hLower ψ n hn
      hta hEndFuture hMacro (fun t ht=>(hSelf t ht).2.2.2) (fun t ht=>(hSelf t ht).1)
      (fun t ht=>(hSelf t ht).2.2.1) hCur hTime0' hCrossAt hSame
  refine ⟨v,hv,hTime,Φ,hΦ,sout,hsout,hRoot,hUnique,hNearPaid,hStatePaid,
    hPhysical,hPhysRoot,hPhysJet,hPhysUnique,?_⟩
  rw [hTime] at hClockBound
  rw [hPhysicalTime]
  have he:ta/τ+sout-(te/τ+ell q L n/lambda+
      ((Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda+Ta)-
        Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)=
      (ta/τ-(te/τ+ell q L n/lambda+
        (Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda-
          Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda))+(sout-Ta):=by ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add hClockBound hNearPaid)).trans_eq (by ring)

end EulerLean.Patch.SourceReceiverOutgoingTime
