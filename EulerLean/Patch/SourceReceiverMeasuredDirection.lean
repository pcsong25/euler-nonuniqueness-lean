import EulerLean.Patch.SourceReceiverOutgoingTime
import EulerLean.Patch.ActualMeasuredScatteringDirection
import EulerLean.Patch.OriginalMeasuredDirectionPayment
import EulerLean.Patch.SourceReceiverSignedSectionClock
import EulerLean.Patch.OriginalMeasuredPhaseInputs

/-! Genuine all-index outgoing time and measured-direction laws on original Sections.
The fixed incoming orbit is matched to the original top state by one rotation.
The corrected canonical phase retains P(hStar), the real initial/entry quiet errors,
and the incoming reference angle. Ordinary future arc guards remain explicit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceReceiverMeasuredDirection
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
open FullChartSmooth PhasePrimitive
open scoped ENNReal Topology
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open SelectedFineTriangularWeightedRemainderHelper SelectedMaterialAuxiliaryComparison
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyMatchedLowerCoordinatePhaseC1
open QuietHierarchyEulerParameterFamily (Parameters)



private theorem primitive_bound : ∃ Cp:ℝ,0<Cp ∧
    (∀u∈Icc (-(1:ℝ)/16) (1/16),∀v∈Icc (-(1:ℝ)/16) (1/16),|P u-P v|≤Cp*|u-v|) ∧
    ∀u∈Icc (-(1:ℝ)/16) (1/16),|P u|≤Cp*|u| := by
  obtain ⟨Cp,hCp,hBound⟩:=PhasePrimitive.exists_bound_deriv_P_near_zero
  have hd (s:ℝ) (hs:s∈Icc (-(1:ℝ)/16) (1/16)) :
      HasDerivWithinAt P (deriv P s) (Icc (-(1:ℝ)/16) (1/16)) s := by
    have hh:=PhasePrimitive.hasDerivAt_P (u:=s) (by linarith only [hs.1])
    rw [hh.deriv]
    exact hh.hasDerivWithinAt
  have hD (s:ℝ) (hs:s∈Icc (-(1:ℝ)/16) (1/16)) : ‖deriv P s‖≤Cp := by
    rw [Real.norm_eq_abs]
    exact hBound s ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hLip (u:ℝ) (hu:u∈Icc (-(1:ℝ)/16) (1/16)) (v:ℝ) (hv:v∈Icc (-(1:ℝ)/16) (1/16)) :
      |P u-P v|≤Cp*|u-v| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-(1:ℝ)/16) (1/16)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hD hv hu
  refine ⟨Cp,hCp,hLip,?_⟩
  intro u hu
  simpa only [P_zero,sub_zero] using hLip u hu 0 (by norm_num)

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
    ∀(Q:Circle),RotationNormalization.rotateState Q (u 0)=uRef Ta→1024≤K→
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
          (2/(lambda*mStar))*(Cz*ζ)+accuracy ∧
        ∃Θ:ℝ,(Circle.exp Θ:Plane)=ExitMap.exitDirection (Yc sout) ∧
          |Θ-(-tout/τ+OriginalMeasuredDirection.outgoingConstant Ta hStar Q-θref)|≤accuracy :=by
  obtain ⟨Cφ,hCφ,hCanonical⟩:=OriginalJointCanonicalPhase.exists_bound (X:=Unit)
  obtain ⟨Cp,hCp,hLip,hPabs⟩:=primitive_bound
  obtain ⟨Ta,hTa,hRefRoot,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,hTimeFactory⟩:=
    SourceReceiverOutgoingTime.exists_accuracy (B:=B) (ε:=ε) (η:=η) (A:=A) (Mr:=Mr) (C₀:=C₀)
      (Csched:=Csched) (ap:=ap) (Cgeo:=Cgeo) (Λ:=Λ) (J:=J) (Cg:=Cg) (τStar:=τStar)
      (Cphase:=Cphase) (Cres:=Cres) (Centry:=Centry) (Cboot:=Cboot) (Cz:=Cz)
      hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hStarMax hBoot hCz ha hcGap
      uRef hu hfree hAref hVref hUref hCref hRout hu0
  refine ⟨Ta,hTa,hRefRoot,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,?_⟩
  intro accuracy hAccuracy
  let D:=72*Real.pi+1
  have hD:0<D:=by dsimp only [D];positivity
  let κ:=min (1/8192:ℝ) (min accuracy (accuracy/(2*D)))
  have hκ:0<κ:=lt_min (by norm_num) (lt_min hAccuracy (by positivity))
  have hκTiny:κ≤1/8192:=min_le_left _ _
  have hκAccuracy:κ≤accuracy:=(min_le_right _ _).trans (min_le_left _ _)
  have hκCost:κ*(2*D)≤accuracy:=(le_div_iff₀ (show 0<2*D by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨σ,hσ,hσMax,hTimeAll⟩:=hTimeFactory κ hκ
  refine ⟨σ,hσ,hσMax,?_⟩
  filter_upwards [hTimeAll,OriginalMeasuredDirectionPayment.direction_price_on_schedule
    (B:=B) (C:=C) (Cphase:=Cφ) (Cp:=Cp) (Csched:=Csched) hq hCφ hCp.le
      (show 0<accuracy/2 by positivity)] with L hTimeL hPriceL
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource Q hMatch hK hEstimate ψ n hn
  dsimp only
  intro te ent V θ ζ tol bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hScheduleT hScheduleE hCompact hDeep hEndFuture hMacro hGapAt hHighAt hPre hSection hζ hTol0 hTolσ hPhase hSame
  let τ:=tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μT:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μQ:=QuietHierarchyInitialCarrier.tag eQ p
  let ta:=firstTime (physicalDifference q L n μ) hStar
  have hτ:0<τ:=tau_pos q L n
  have hTp:0<Tplus:=hTa.trans hTaTp
  have htaH:ta≤ta+τ*Tplus:=le_add_of_nonneg_right (mul_nonneg hτ.le hTp.le)
  have hMacroAt:=fun t (ht:t∈Icc (0:ℝ) ta)=>hMacro t ⟨ht.1,ht.2.trans htaH⟩
  obtain ⟨v,hv,hTime,Φ,hΦ,sout,hsout,hRoot,hUnique,hNear,hState,hPhysical,hPhysRoot,hPhysJet,hPhysUnique,hClock⟩:=
    hTimeL degrees hNum hQuiet hTag hLower ha₀ hSource hEstimate ψ n hn
      te ent V θ ζ tol bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
      hScheduleT hScheduleE hCompact hDeep hEndFuture hMacro hGapAt hHighAt hPre hSection hζ hTol0 hTolσ hPhase hSame
  have hBefore:∀t∈Ico (0:ℝ) te,physicalDifference q L n μ t<hStar:=by
    intro t ht
    exact (le_abs_self _).trans_lt ((hPre t ⟨ht.1,ht.2.le⟩).trans_lt (half_lt_self hh))
  obtain ⟨v0,hv0,hTime0,hCross,hWeak,_,hCur,Φmat,G,hClosed,hCoarse,hUnit,hAux,hPrefix⟩:=
    section_first_time hte hEnt hDeadline hBefore hSection
  have hTime0' : time te τ v0=ta:=hTime0
  have hta:0<ta:=hTime0' ▸ (lt_add_of_le_of_pos hte (mul_pos hτ (hEnt.trans_lt hv0.1)))
  have hta1:ta≤1:=htaH.trans hEndFuture
  have hCrossAt:unstable q L n μT ta-unstable q L n μQ ta=hStar:=by
    change physicalDifference q L n μ ta=hStar
    rw [←hTime0']
    exact hCross
  have hSelf (t:ℝ)(ht:t∈Icc (0:ℝ) ta):=hWeak t (by rwa [hTime0']) (Fin.last n)
  have hBox:∀t∈Icc (0:ℝ) ta,axes q L n μT t∈SourceQuietChartClosure.sourceBox:=
    fun t ht=>(hSelf t ht).2.2.2
  have hCore:=fun t ht=>(hSelf t ht).1
  have hVar:=fun t ht=>(hSelf t ht).2.2.1
  let nf:Fin (N+1):=⟨n,Nat.lt_succ_of_lt hn⟩
  obtain ⟨θN,hθ,hJoint,hEnd,hAgree⟩:=hCanonical hq hδ hδmax hrn hrnmax hC degrees hNum
    hQuiet hTag hLower (fun _:Unit=>ψ) (fun _:Unit=>ta) continuous_const continuous_const
    (fun _=>hta) (fun _=>hta1) nf hn (fun _=>hMacroAt) (fun _=>hBox) (fun _=>hCore) (fun _=>hVar)
  have hS:ta/τ∈Icc (0:ℝ) (ta/τ):=⟨div_nonneg hta.le hτ.le,le_rfl⟩
  have hZeroTime:time 0 τ (ta/τ)=ta:=by simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hBounds:=OriginalReceiverStoppedCharts.on_event (te:=0) (S:=ta/τ)
    hq hδ hδmax hrn hrnmax hC hta hta1 degrees hNum hQuiet hTag hLower ψ nf hn le_rfl
    (div_nonneg hta.le hτ.le) (by change time 0 τ (ta/τ)≤ta;rw [hZeroTime]) hMacroAt hBox hCore hVar
  have hQentry:|unstable q L n μQ ta|≤|B| *ReferenceBox.width q L n:=by
    have hb:=(hBounds.2 (ta/τ) hS).1
    change |unstable q L n μQ (time 0 τ (ta/τ))|≤_ at hb
    rwa [hZeroTime] at hb
  have hQzero:|unstable q L n μQ 0|≤|B| *ReferenceBox.width q L n:=by
    simpa only [ActualReceiverShapeBounds.state,time,mul_zero,add_zero,ite_true] using
      (hBounds.2 0 ⟨le_rfl,hS.1⟩).1
  let U:=fun s=>ActualSaddle.U (axes q L n μT (time 0 τ s)).1.1 (axes q L n μT (time 0 τ s)).1.2
  have hInitAxes:axes q L n μT 0=axes q L n μQ 0:=by
    unfold axes
    congr 1
    funext i
    have he:μT n i 0=μQ n i 0:=(hLower ψ nf hn i).2.2.1
    rw [he]
  have hUentry:U (ta/τ)=unstable q L n μT ta:=by
    dsimp only [U]
    rw [hZeroTime]
    exact (SourceQuietChartPaths.coordinates (hBox ta ⟨hta.le,le_rfl⟩)).1.symm
  have hUzero:U 0=unstable q L n μQ 0:=by
    dsimp only [U]
    simp only [time,mul_zero,add_zero]
    rw [←(SourceQuietChartPaths.coordinates (hBox 0 ⟨le_rfl,hta.le⟩)).1]
    exact congrArg (fun z:FullChartSmooth.AxesOffset=>ContinuousUnstableObservable.value z.1) hInitAxes
  have hNearEntry:U (ta/τ)∈Icc (-(1:ℝ)/16) (1/16):=by
    rw [hUentry]
    simpa only [mem_Icc,neg_div,unstable] using
      abs_le.mp (SourceQuietChartPaths.coordinates (hBox ta ⟨hta.le,le_rfl⟩)).2.2.2.1
  have hNearZero:U 0∈Icc (-(1:ℝ)/16) (1/16):=by
    dsimp only [U]
    simp only [time,mul_zero,add_zero]
    rw [←(SourceQuietChartPaths.coordinates (hBox 0 ⟨le_rfl,hta.le⟩)).1]
    simpa only [mem_Icc,neg_div,unstable] using
      abs_le.mp (SourceQuietChartPaths.coordinates (hBox 0 ⟨le_rfl,hta.le⟩)).2.2.2.1
  have hStarBox:hStar∈Icc (-(1:ℝ)/16) (1/16):=by constructor <;> linarith only [hh,hStarMax]
  have hPrimitiveEntry:|PhasePrimitive.P (U (ta/τ))-PhasePrimitive.P hStar|≤Cp*|B| *ReferenceBox.width q L n:=by
    have hc:U (ta/τ)-hStar=unstable q L n μQ ta:=by rw [hUentry];linarith only [hCrossAt]
    exact ((hLip _ hNearEntry _ hStarBox).trans_eq (by rw [hc])).trans
      ((mul_le_mul_of_nonneg_left hQentry hCp.le).trans_eq (by ring))
  have hPrimitiveZero:|PhasePrimitive.P (U 0)|≤Cp*|B| *ReferenceBox.width q L n:=by
    exact ((hPabs _ hNearZero).trans_eq (by rw [hUzero])).trans
      ((mul_le_mul_of_nonneg_left hQzero hCp.le).trans_eq (by ring))
  have hCorrected:=((hθ ()).2.2.2.2.2.2.2 (ta/τ) hS).2
  simp only [add_zero] at hCorrected
  have hDir:=OriginalMeasuredDirection.direction_bound (τ:=τ) (ta:=ta) (sout:=sout) (Ta:=Ta) (hStar:=hStar) (Ctime:=1) (Δ:=|sout-Ta|)
    hτ.ne' (θN ()) U Q hCorrected hPrimitiveEntry hPrimitiveZero (by simpa only [one_mul] using (le_refl |sout-Ta|))
  let β:=OriginalMeasuredDirection.outgoingAngle (θN ()) (ta/τ) Q-θref
  let target:=-(ta+τ*sout)/τ+OriginalMeasuredDirection.outgoingConstant Ta hStar Q-θref
  have hβ:|β-target|≤Cφ*OriginalMeasuredDirection.angularPrice q L C ta n*(ta/τ)+
      2*Cp*|B| *ReferenceBox.width q L n+κ/2:=by
    have he:β-target=OriginalMeasuredDirection.outgoingAngle (θN ()) (ta/τ) Q-
        (θN () 0-(ta+τ*sout)/τ+OriginalMeasuredDirection.outgoingConstant Ta hStar Q):=by
      dsimp only [β,target]
      rw [(hθ ()).2.2.1]
      ring
    rw [he]
    have hp:|OriginalMeasuredDirection.outgoingAngle (θN ()) (ta/τ) Q-
        (θN () 0-(ta+τ*sout)/τ+OriginalMeasuredDirection.outgoingConstant Ta hStar Q)|≤
        Cφ*OriginalMeasuredDirection.angularPrice q L C ta n*(ta/τ)+2*Cp*|B| *ReferenceBox.width q L n+|sout-Ta|:=by
      convert hDir using 1
      dsimp only [OriginalMeasuredDirection.angularPrice]
      ring
    exact hp.trans (add_le_add (le_refl _) hNear)
  have hCoords:=SourceQuietChartPaths.coordinates (hBox ta ⟨hta.le,le_rfl⟩)
  have hIntrinsic:=hΦ ta ⟨hta.le,le_rfl⟩
  dsimp only [action,unstable,stable,offset] at hIntrinsic
  change axes q L n μT ta=inverseTuple
    ((Intrinsic.A (axes q L n μT ta).1.1 (axes q L n μT ta).1.2,
      ContinuousUnstableObservable.value (axes q L n μT ta).1,
      CanonicalQuietStopMonitorsC1.stableValue (axes q L n μT ta).1),(Φ ta,(axes q L n μT ta).2)) at hIntrinsic
  rw [hCoords.1,hCoords.2.1] at hIntrinsic
  have hCircleAgree:=hAgree () (ta/τ) hS (Φ ta) (by dsimp only;rw [hZeroTime];exact hIntrinsic)
  have hBeta:Circle.exp β=Circle.exp (Φ ta-θref)*Q:=by
    dsimp only [β,OriginalMeasuredDirection.outgoingAngle,OriginalMeasuredDirection.sectionAngle]
    simp only [sub_eq_add_neg,Circle.exp_add,Circle.exp_arg]
    rw [←hCircleAgree]
    ac_rfl
  let y:Configuration:=fun i=>centers (SourceNormalizationExteriorC1.components ta τ (d q L n) (μ 1 n)) i sout-
    SourceRigidResidual.mean (fun j=>centers (SourceNormalizationExteriorC1.components ta τ (d q L n) (μ 1 n)) j sout)
  have hMatchRef:SourceArcCenteredReference.reference (Circle.exp (Φ ta-θref)) uRef Ta=
      SourceArcCenteredReference.reference (Circle.exp (Φ ta-θref)*Q) u 0:=by
    rw [SourceArcCenteredReference.reference,←hMatch]
    funext i
    fin_cases i <;> simp [SourceArcCenteredReference.reference,RotationNormalization.rotateState,
      RotationNormalization.rotateConfiguration,centralState,CenteredGeometry.points,rotation_apply]
  rw [←hBeta] at hMatchRef
  have hNearRef:‖y-SourceArcCenteredReference.reference (Circle.exp β) u 0‖≤κ/2:=by
    rw [←hMatchRef]
    exact hState
  obtain ⟨θActual,hCont,hActual⟩:=ActualMeasuredScatteringDirection.lift_actual_family (X:=Unit)
    ha₀ hK hSource (fun _=>y) continuous_const (fun _=>β) continuous_const (fun _=>
      hNearRef.trans_lt (by linarith only [hκTiny] : κ/2<1/4096))
  have hAgeHit:ta/τ≤Csched*(1+ell q L n):=by
    have hTime' : time te τ v=ta:=hTime
    have he:ta/τ=te/τ+v:=by rw [←hTime'];dsimp only [time];field_simp [hτ.ne']
    rw [he]
    exact (add_le_add (le_refl _) hv.2.le).trans hSchedule
  have hPrice:=hPriceL n ta hta hta1 hAgeHit
  have hLiftPay:|θActual ()-β|≤72*Real.pi*(κ/2):=
    (hActual ()).2.1.trans (mul_le_mul_of_nonneg_left hNearRef (by positivity))
  have hFinal:|θActual ()-target|≤accuracy:=by
    have hTriangle:|θActual ()-target|≤|θActual ()-β|+|β-target|:=abs_sub_le _ _ _
    have hPaid:Cφ*OriginalMeasuredDirection.angularPrice q L C ta n*(ta/τ)+
        2*Cp*|B| *ReferenceBox.width q L n≤accuracy/2:=hPrice
    dsimp only [D] at hκCost
    nlinarith only [hTriangle,hLiftPay,hβ,hPaid,hκCost,hAccuracy]
  refine ⟨v,hv,hTime,Φ,hΦ,sout,hsout,hRoot,hUnique,?_,?_,hPhysical,hPhysRoot,hPhysJet,hPhysUnique,
    ?_,θActual (),(hActual ()).1,hFinal⟩
  · exact hNear.trans (by linarith only [hκAccuracy])
  · exact hState.trans (by linarith only [hκAccuracy])
  · exact hClock.trans (add_le_add (le_refl _) hκAccuracy)

end EulerLean.Patch.SourceReceiverMeasuredDirection
