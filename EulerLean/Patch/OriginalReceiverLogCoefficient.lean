import EulerLean.Patch.SelectedInheritedReceiverEstimate
import EulerLean.Patch.OriginalReceiverCorrectedClock
import EulerLean.Patch.NeutralLogPotentialDecay
import EulerLean.Patch.OriginalReceiverUniformAmplitude

/-! Actual original entry payment and logarithmic crossing time with the
true forcing coefficient; every physical stop and supplied endpoint remain explicit. -/
set_option autoImplicit false
noncomputable section

namespace EulerLean.Patch.OriginalReceiverLogCoefficient
open Set Filter MeasureTheory Euler Vortex Scales ReceiverCoefficient SignedCoefficient
open CurrentWeightedDifferenceIntegral
open scoped Topology

private theorem log_price {amp target m E:ℝ} (hm:0<m) (hTarget:m≤target)
    (hError:|amp-target|≤E) (hSmall:E≤m/2):
    m/2≤amp ∧ |Real.log amp-Real.log target|≤(2/m)*E:=by
  have hAmp:m/2≤amp:=by linarith only [(abs_le.mp hError).1,hTarget,hSmall]
  have hTargetHalf:m/2≤target:=by linarith only [hTarget,hm]
  have hLog:=NeutralLogPotentialDecay.abs_log_sub_le (half_pos hm) hAmp hTargetHalf
  have hFactor:(m/2)⁻¹=2/m:=by field_simp
  rw [hFactor] at hLog
  exact ⟨hAmp,hLog.trans (mul_le_mul_of_nonneg_left hError (by positivity))⟩

private theorem replace_clock {amp target m E s ell hStar delay entryQ err:ℝ}
    (hm:0<m) (hTarget:m≤target) (hError:|amp-target|≤E) (hSmall:E≤m/2)
    (hClock:|s-(ell+Real.log hStar-Real.log amp-delay+entryQ)/lambda|≤err):
    0<amp ∧ |s-(ell+Real.log hStar-Real.log target-delay+entryQ)/lambda|≤err+(2/(lambda*m))*E:=by
  obtain ⟨hAmp,hLog⟩:=log_price hm hTarget hError hSmall
  have hDiff:|(ell+Real.log hStar-Real.log amp-delay+entryQ)/lambda-
      (ell+Real.log hStar-Real.log target-delay+entryQ)/lambda|≤(2/(lambda*m))*E:=by
    rw [←sub_div,show (ell+Real.log hStar-Real.log amp-delay+entryQ)-
      (ell+Real.log hStar-Real.log target-delay+entryQ)= -(Real.log amp-Real.log target) by ring,
      abs_div,abs_neg,abs_of_pos lambda_pos]
    exact (div_le_div_of_nonneg_right hLog lambda_pos.le).trans_eq (by field_simp)
  refine ⟨(half_pos hm).trans_le hAmp,?_⟩
  exact (abs_sub_le s ((ell+Real.log hStar-Real.log amp-delay+entryQ)/lambda)
    ((ell+Real.log hStar-Real.log target-delay+entryQ)/lambda)).trans (add_le_add hClock hDiff)

open ConfigurationField FullChartSmooth SourceNormalizationJetsC1 CorrectedEnergyStatic
open CanonicalSpatialRescaling ClusterCorrectedTransport HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1 PresectionDonorCoverage PresectionReceiverTail
open QuietHierarchyEulerParameterFamily (Parameters)

/-- The genuine original stopped-entry producer controls D for ANY
material phase lifts, since the expanding coordinate is lift independent.
The preliminary donor requirements are conditional on te>0 exactly as
in the original producer, including the physical-zero branch. -/
theorem inherited_amplitude
    {q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres C Csched entryTol:ℝ}
    {N:ℕ}{hq₀:1<q}(p:Parameters q L B N)(u:ℝ→VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hL:0<L)
    (hEstimate:SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres C Csched entryTol N p u eQ eT):
    ∀ψ:ℝ,∀n:ℕ,n<N→∀T te:ℝ,0<T→T≤1→0≤te→te≤T→
    T≤Csched*(∑j∈Finset.Icc n N,tau q L j*(1+ell q L j))→
    te≤Csched*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j))→
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z:=TransportedCanonicalReference.reference 1 (Ω 1)
    let core:=fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    (∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(R L j:Plane)) t≤δ*R L j)→
    (∀t∈Icc (0:ℝ) T,∀j≤n,CenteredChart.axesCLM
      (fun i=>center (density (d q L j) 1 (μ 1 j i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀j≤n,core j t≤d q L j*rn)→
    (∀t∈Icc (0:ℝ) T,∀j≤N,n<j→∀i l:Fin 4,l≠i→(ap/2)*d q L j≤‖centers (μ 1 j) i t-centers (μ 1 j) l t‖)→
    (∀t∈Icc (0:ℝ) T,∀j≤N,n<j→core j t≤d q L j*(ap/64))→
    (∀t∈Ioo (0:ℝ) te,(∑i:Fin 4,variance (μ 1 n i t))≤8*CQ*(a q L n)^2)→
    (0<te→CompactThrough q L Cgeo te (n+1) (μ 1))→
    (0<te→∀m,n+1≤m→m+1≤N→ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1))→
    ∀φ:Fin 2→ℝ→ℝ,|MaterialReceiverExpandingEquation.difference q L te n μ φ 0|/epsilon q L n≤entryTol:=by
  intro ψ n hn T te hT hT1 hte hteT hScheduleT hScheduleE
  dsimp only
  intro hMacro hBox hCore hGap hHigh hVar hCompact hDeep φ
  obtain ⟨Φ,G,hPhase,hRows,hJets,hClosed,hGraph,hSharp,hZero,hAll,hExpLow,hExpHigh,hW,hD⟩:=
    hEstimate ψ n hn T te hT hT1 hte hteT hScheduleT hScheduleE
      hMacro hBox hCore hGap hHigh hVar hCompact hDeep
  have hSame:MaterialReceiverExpandingEquation.difference q L te n
      (fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
        else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ) φ 0=
      MaterialReceiverExpandingEquation.difference q L te n
      (fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
        else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ) (Φ (Fin.last n)) 0:=by rfl
  rw [hSame]
  exact (div_le_iff₀ (epsilon_pos hL q n)).mpr hD

private theorem rate_integral_shift (q L te S:ℝ) (k:ℕ)
    (μT μQ:ℕ→Fin 4→ℝ→Plane→ℝ):
    (∫v in 0..S,OriginalReceiverSignedPrefix.rate q L te k μT μQ v)=
      ∫v in te/tau q L k..te/tau q L k+S,OriginalReceiverSignedPrefix.rate q L 0 k μT μQ v:=by
  have hShift (v:ℝ):OriginalReceiverSignedPrefix.rate q L te k μT μQ v=
      OriginalReceiverSignedPrefix.rate q L 0 k μT μQ (te/tau q L k+v):=by
    simp only [OriginalReceiverSignedPrefix.rate,time,zero_add,mul_add,mul_div_cancel₀ _ (tau_pos q L k).ne']
  calc
    _=∫v in 0..S,OriginalReceiverSignedPrefix.rate q L 0 k μT μQ (te/tau q L k+v):=
      intervalIntegral.integral_congr (fun v _=>hShift v)
    _=_:=by simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (f:=OriginalReceiverSignedPrefix.rate q L 0 k μT μQ) (a:=0) (b:=S) (te/tau q L k)

theorem at_original_crossing {q B δ rn C ε η A Mr hStar C₀ err Csched errClock:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err) (hStarMax:hStar≤1/16) (hErrClock:0<errClock):
    ∀ᶠ L:ℝ in atTop, ∀ {T:ℝ},0<T→T≤1→
    ∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀ {N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀ {K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z:=TransportedCanonicalReference.reference 1 (Ω 1)
    (∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(R L j:Plane)) t≤δ*R L j)→
    (∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
      (centers (μ 1 n)) t≤d q L n*(rn/2))→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(a q L n)^2)→
    (∀t∈Icc (0:ℝ) T,|unstable q L n (μ 1) t|<1/16)→
    ∀Horizon:ℝ,T/τ≤Horizon→Horizon≤Csched*(1+ell q L n)→
    ∀te S:ℝ,0≤te→0≤S→te+τ*S≤T→te/τ≤1→
    ∀ {Λ θ ζ tol Cz ent Cstar:ℝ},
    ∀(φQ:ℝ→ℝ)(Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ)
    (G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ),
    SelectedMaterialSignedGrowth.Prefix q L Λ te S θ ζ tol Cz Mr ent A Cstar hStar N n Ω μ u φQ Φ G→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cstar))→
    let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    let Δ:=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
    let phase:=MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ
    let EU:=(ReceiverMaterialSupremum.errors (epsilon q L n)
      (ReceiverMaterialSupremum.components q L (1/4) Λ te S n μ Φ G rate)).1
    let price:=|Δ 0|/epsilon q L n+Cz*ζ+tol*(1+EU)+err
    Δ S=hStar→
    (∃v∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,phase=v+(m:ℝ)*Real.pi)→price≤ReceiverShootingPhaseInterval.mStar/2→
    let amp:=(epsilon q L n)⁻¹*hStar*weight rate S
    0<amp ∧ |amp-H phase|≤price ∧
      |S-(ell q L n+Real.log hStar-Real.log (H phase)-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+
          SourceSectionDelayPrimitive.Q ((ActualReceiverShapeBounds.state q L n (μ 1) te).2.1))/lambda|≤
        errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price :=by
  filter_upwards [OriginalReceiverUniformAmplitude.on_original_crossing (B:=B) (ε:=ε) (η:=η)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hErr,
    OriginalReceiverCorrectedClock.at_crossing_from_entry (B:=B) (ε:=ε) (η:=η) (Csched:=Csched)
      hq hδ hδmax hrn hrnmax hC hErrClock] with L hAmplitude hClock
  intro T hT hT1 degrees hNumeric N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource ψ n hn
  dsimp only
  intro hMacro hChart hCore hVar hOpen Horizon hH hSchedule te S hte hS hEnd hAge
    Λ θ ζ tol Cz ent Cstar φQ Φ G hPrefix hζ hTol hCross hPhase hSmall
  let τ:=tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let rate0:=OriginalReceiverSignedPrefix.rate q L 0 n (μ 1) (μ 0)
  let Δ:=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
  let phase:=MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ
  let EU:=(ReceiverMaterialSupremum.errors (epsilon q L n)
    (ReceiverMaterialSupremum.components q L (1/4) Λ te S n μ Φ G rate)).1
  let price:=|Δ 0|/epsilon q L n+Cz*ζ+tol*(1+EU)+err
  let amp:=(epsilon q L n)⁻¹*hStar*weight rate S
  obtain ⟨hAmp,hModel⟩:=hAmplitude hT hT1 degrees hNumeric hQuiet hTag hLower ha₀ hSource ψ n hn
    hMacro hChart hCore hVar te S hte hS hEnd hAge φQ Φ G hPrefix hζ hTol hCross
  have hτ:0<τ:=tau_pos q L n
  let nativeEntry:=te/τ
  let nativeExit:=nativeEntry+S
  have hEntry0:0≤nativeEntry:=div_nonneg hte hτ.le
  have hEntryExit:nativeEntry≤nativeExit:=le_add_of_nonneg_right hS
  have hExit: nativeExit∈Icc (0:ℝ) (T/τ):=by
    refine ⟨add_nonneg hEntry0 hS,(le_div_iff₀ hτ).mpr ?_⟩
    change (te/τ+S)*τ≤T
    rw [add_mul,div_mul_cancel₀ _ hτ.ne',mul_comm S τ]
    exact hEnd
  have hPhysical:time 0 τ nativeExit=time te τ S:=by
    change 0+τ*(te/τ+S)=te+τ*S
    rw [zero_add,mul_add,mul_div_cancel₀ _ hτ.ne']
  have hEntryPhysical:time 0 τ nativeEntry=te:=by
    change 0+τ*(te/τ)=te
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTime:time te τ S∈Icc (0:ℝ) T:=⟨add_nonneg hte (mul_nonneg hτ.le hS),hEnd⟩
  have hShapeT:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 1) (hChart _ hTime)
  have hShapeQ:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 0)
    (interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 _ ⟨hTime.1,hTime.2.trans hT1⟩ n).1)
  change (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time te τ S)).1=
    ActualReceiverShapeBounds.state q L n (μ 0) (time te τ S) at hShapeQ
  change (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time te τ S)).1.2.1-
    (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time te τ S)).1.2.1=hStar at hCross
  rw [hShapeT,hShapeQ] at hCross
  have hCross0:(ActualReceiverShapeBounds.state q L n (μ 1) (time 0 τ nativeExit)).2.1-
      (ActualReceiverShapeBounds.state q L n (μ 0) (time 0 τ nativeExit)).2.1=hStar:=by
    rw [hPhysical]
    exact hCross
  have hClockData:=hClock hT hT1 degrees hNumeric hQuiet hTag hLower ψ n hn
    hMacro hChart hCore hVar hOpen hH hSchedule nativeExit hExit hStar ⟨hh.le,hStarMax⟩ hh hCross0
    nativeEntry ⟨hEntry0,hEntryExit⟩
  have hClockPrice:=hClockData.2.2.2
  change |nativeExit-nativeEntry-(ell q L n+Real.log hStar-
    Real.log ((epsilon q L n)⁻¹*hStar*Real.exp (-(∫v in nativeEntry..nativeExit,rate0 v)))-
      (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+
        SourceSectionDelayPrimitive.Q ((ActualReceiverShapeBounds.state q L n (μ 1) (time 0 τ nativeEntry)).2.1))/lambda|≤errClock at hClockPrice
  have hShift:(∫v in 0..S,rate v)=∫v in nativeEntry..nativeExit,rate0 v:=
    rate_integral_shift q L te S n (μ 1) (μ 0)
  rw [←hShift,hEntryPhysical,show nativeExit-nativeEntry=S by dsimp only [nativeExit];ring] at hClockPrice
  obtain ⟨v,hv,m,hPhaseEq⟩:=hPhase
  have hCoefficient:H phase=H v:=by
    change phase=v+(m:ℝ)*Real.pi at hPhaseEq
    rw [hPhaseEq]
    exact MaterialReceiverSectionPhase.coefficient_periodic.int_mul m v
  have hLower:ReceiverShootingPhaseInterval.mStar≤H phase:=by
    rw [hCoefficient]
    exact (ReceiverShootingPhaseInterval.properties.2.2.2.2.2.2.2 v hv).1
  obtain ⟨_,hFinal⟩:=replace_clock ReceiverShootingPhaseInterval.properties.1 hLower hModel hSmall hClockPrice
  exact ⟨hAmp,hModel,hFinal⟩


private theorem exists_Q_bound:∃Cq≥(1:ℝ),∀{u:ℝ},|u|≤1/16→
    |SourceSectionDelayPrimitive.Q u|≤Cq*|u|:=by
  obtain ⟨Cq,hCq,hD⟩:=SourceSectionDelayPrimitive.exists_bound_D
  refine ⟨Cq,hCq,?_⟩
  intro u hu
  have hUI: u∈Icc (-(1:ℝ)/16) (1/16):=by
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hSub:uIcc (0:ℝ) u⊆Icc (-(1:ℝ)/16) (1/16):=
    ordConnected_Icc.uIcc_subset (by norm_num) hUI
  have hi:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=u)
    (f:=SourceSectionDelayPrimitive.D) (C:=Cq) (fun v hv=>by
      rw [Real.norm_eq_abs]
      exact hD v (hSub (uIoc_subset_uIcc hv)))
  simpa only [SourceSectionDelayPrimitive.Q,Real.norm_eq_abs,sub_zero] using hi

private theorem entry_Q_small {q Cq entryTol B errQ:ℝ} (hq:3≤q) (hCq:0≤Cq)
    (hEntry:0≤entryTol) (hErrQ:0<errQ):
    ∀ᶠL:ℝ in atTop,∀n:ℕ,Cq*(entryTol*epsilon q L n+|B| *ReferenceBox.width q L n)≤lambda*errQ:=by
  let P:=Cq*(entryTol+|B|)
  have hP:0≤P:=mul_nonneg hCq (add_nonneg hEntry (abs_nonneg B))
  filter_upwards [EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one
    (by norm_num) hP (mul_pos lambda_pos hErrQ) 0 0,eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro n
  have hBound:=(hPay n).2.1.trans (hPay n).2.2
  simp only [pow_zero,zero_mul,Real.exp_zero,mul_one] at hBound
  have hε:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hw:0≤ReferenceBox.width q L n:=add_nonneg
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hD:0≤(D q L n)⁻¹:=inv_nonneg.mpr (D_pos (L_pos_of_log_eight_le hL) q n).le
  have hBase:P*(epsilon q L n+ReferenceBox.width q L n)≤lambda*errQ:=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) hP).trans hBound
  apply le_trans _ hBase
  dsimp only [P]
  calc
    _≤Cq*((entryTol+|B|)*(epsilon q L n+ReferenceBox.width q L n)):=
      mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hEntry hw,mul_nonneg (abs_nonneg B) hε]) hCq
    _=_:=by ring

/-- The genuine inherited estimate and Prefix upper bound pay all entry
prices. PLUS Q(entry) is retained exactly and is then paid uniformly. -/
theorem at_original_crossing_with_entry {q B δ rn C ε η A Mr hStar C₀ err Csched errClock ap Cgeo Λ J Cg τStar Cphase Cres Centry entryTol errQ:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err) (hStarMax:hStar≤1/16) (hErrClock:0<errClock) (hEntryTol:0≤entryTol) (hErrQ:0<errQ):
    ∀ᶠ L:ℝ in atTop, ∀ {T:ℝ},0<T→T≤1→
    ∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀ {N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀ {K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo C Λ J Cg τStar Cphase Cres Centry Csched entryTol N p u eQ eT→
    ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z:=TransportedCanonicalReference.reference 1 (Ω 1)
    (∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(R L j:Plane)) t≤δ*R L j)→
    (∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
      (centers (μ 1 n)) t≤d q L n*(rn/2))→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(a q L n)^2)→
    (∀t∈Icc (0:ℝ) T,|unstable q L n (μ 1) t|<1/16)→
    ∀Horizon:ℝ,T/τ≤Horizon→Horizon≤Csched*(1+ell q L n)→
    ∀te S:ℝ,0≤te→0≤S→te+τ*S≤T→te/τ≤1→
    T≤Csched*(∑j∈Finset.Icc (n:ℕ) N,tau q L j*(1+ell q L j))→
    te≤Csched*(∑j∈Finset.Icc ((n:ℕ)+1) N,tau q L j*(1+ell q L j))→
    (∀t∈Icc (0:ℝ) T,∀j≤(n:ℕ),CenteredChart.axesCLM
      (fun i=>center (density (d q L j) 1 (μ 1 j i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀j≤(n:ℕ),SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (centers (μ 1 j)) t≤d q L j*rn)→
    (∀t∈Icc (0:ℝ) T,∀j≤N,(n:ℕ)<j→∀i l:Fin 4,l≠i→
      (ap/2)*d q L j≤‖centers (μ 1 j) i t-centers (μ 1 j) l t‖)→
    (∀t∈Icc (0:ℝ) T,∀j≤N,(n:ℕ)<j→SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (centers (μ 1 j)) t≤d q L j*(ap/64))→
    (0<te→CompactThrough q L Cgeo te ((n:ℕ)+1) (μ 1))→
    (0<te→∀m,(n:ℕ)+1≤m→m+1≤N→ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1))→
    ∀ {θ ζ tol Cz ent Cstar:ℝ},
    ∀(φQ:ℝ→ℝ)(Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ)
    (G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ),
    SelectedMaterialSignedGrowth.Prefix q L Λ te S θ ζ tol Cz Mr ent A Cstar hStar N n Ω μ u φQ Φ G→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cstar))→
    let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    let Δ:=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
    let phase:=MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ
    let price:=entryTol+Cz*ζ+tol*(1+A)+err
    0≤tol→Δ S=hStar→
    (∃v∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,phase=v+(m:ℝ)*Real.pi)→price≤ReceiverShootingPhaseInterval.mStar/2→
    let amp:=(epsilon q L n)⁻¹*hStar*weight rate S
    0<amp ∧ |amp-H phase|≤price ∧
      |S-(ell q L n+Real.log hStar-Real.log (H phase)-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+
          SourceSectionDelayPrimitive.Q ((ActualReceiverShapeBounds.state q L n (μ 1) te).2.1))/lambda|≤
        errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price ∧
      |S-(ell q L n+Real.log hStar-Real.log (H phase)-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v))/lambda|≤
        errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price+errQ :=by
  obtain ⟨Cq,hCq,hQBound⟩:=exists_Q_bound
  have hCq0:0≤Cq:=zero_le_one.trans hCq
  filter_upwards [at_original_crossing (B:=B) (ε:=ε) (η:=η) (Csched:=Csched)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hErr hStarMax hErrClock,
    entry_Q_small (B:=B) hq hCq0 hEntryTol hErrQ] with L hClock hQPaid
  intro T hT hT1 degrees hNumeric N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource hEstimate ψ n hn
  dsimp only
  intro hMacro hChart hCore hVar hOpen Horizon hH hSchedule te S hte hS hEnd hAge
    hScheduleT hScheduleE hBoxAll hCoreAll hGap hHigh hCompact hDeep
    θ ζ tol Cz ent Cstar φQ Φ G hPrefix hζ hTol hTol0 hCross hPhase hSmall
  let τ:=tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let Δ:=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
  let EU:=(ReceiverMaterialSupremum.errors (epsilon q L n)
    (ReceiverMaterialSupremum.components q L (1/4) Λ te S n μ Φ G rate)).1
  have hteT:te≤T:=(le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hS)).trans hEnd
  have hVarPre:∀t∈Ioo (0:ℝ) te,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(a q L n)^2:=by
    intro t ht
    exact hVar t ⟨ht.1.le,ht.2.le.trans hteT⟩
  have hInit:=inherited_amplitude p u eQ eT (L_pos_of_log_eight_le hNumeric.1) hEstimate
    ψ n hn T te hT hT1 hte hteT hScheduleT hScheduleE
      hMacro hBoxAll hCoreAll hGap hHigh hVarPre hCompact hDeep (Φ (Fin.last n))
  have hTimeEntry:te∈Icc (0:ℝ) T:=⟨hte,hteT⟩
  let entryU:=(ActualReceiverShapeBounds.state q L n (μ 1) te).2.1
  have hBoth:=OriginalReceiverStoppedCharts.on_event hq hδ hδmax hrn hrnmax hC hT hT1
    degrees hNumeric hQuiet hTag hLower ψ n hn hte hS hEnd hMacro hChart hCore hVar
  have hQuietEntry:|(ActualReceiverShapeBounds.state q L n (μ 0) te).2.1|≤|B| *ReferenceBox.width q L n:=by
    simpa only [μ,time,mul_zero,add_zero,ite_true] using (hBoth.2 0 ⟨le_rfl,hS⟩).1
  have hShapeT0:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 1) (hChart te hTimeEntry)
  have hShapeQ0:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 0)
    (interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 te ⟨hte,hteT.trans hT1⟩ n).1)
  change (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 0) n (Φ (Fin.last n) 0) te).1=
    ActualReceiverShapeBounds.state q L n (μ 0) te at hShapeQ0
  have hDifference0:Δ 0=entryU-(ActualReceiverShapeBounds.state q L n (μ 0) te).2.1:=by
    dsimp only [Δ,MaterialReceiverExpandingEquation.difference,time]
    simp only [mul_zero,add_zero]
    rw [hShapeT0,hShapeQ0]
  have hDentry:|Δ 0|≤entryTol*epsilon q L n:=
    (div_le_iff₀ (epsilon_pos (L_pos_of_log_eight_le hNumeric.1) q n)).mp hInit
  have hEntryU:|entryU|≤entryTol*epsilon q L n+|B| *ReferenceBox.width q L n:=by
    have he:entryU=Δ 0+(ActualReceiverShapeBounds.state q L n (μ 0) te).2.1:=by linarith only [hDifference0]
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add hDentry hQuietEntry)
  have hQSmallActual:|SourceSectionDelayPrimitive.Q entryU|≤lambda*errQ:=
    ((hQBound (show |entryU|≤1/16 from (hOpen te hTimeEntry).le)).trans
      (mul_le_mul_of_nonneg_left hEntryU hCq0)).trans (hQPaid n)
  have hEU:EU≤A:=(hPrefix.2.2.2.2.2.2.2.2.2.2.2 hζ hTol).1
  have hEUPrice:tol*(1+EU)≤tol*(1+A):=mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hEU) hTol0
  have hPrice:|Δ 0|/epsilon q L n+Cz*ζ+tol*(1+EU)+err≤entryTol+Cz*ζ+tol*(1+A)+err:=by
    linarith only [hInit,hEUPrice]
  obtain ⟨hAmp,hModel,hTime⟩:=hClock hT hT1 degrees hNumeric hQuiet hTag hLower ha₀ hSource ψ n hn
    hMacro hChart hCore hVar hOpen Horizon hH hSchedule te S hte hS hEnd hAge
      φQ Φ G hPrefix hζ hTol hCross hPhase (hPrice.trans hSmall)
  have hCoeff:0≤2/(lambda*ReceiverShootingPhaseInterval.mStar):=
    div_nonneg (by norm_num) (mul_pos lambda_pos ReceiverShootingPhaseInterval.properties.1).le
  have hTimePaid:=hTime.trans (add_le_add (le_refl errClock) (mul_le_mul_of_nonneg_left hPrice hCoeff))
  refine ⟨hAmp,hModel.trans hPrice,hTimePaid,?_⟩
  have hQdiv:|SourceSectionDelayPrimitive.Q entryU/lambda|≤errQ:=by
    rw [abs_div,abs_of_pos lambda_pos]
    exact (div_le_div_of_nonneg_right hQSmallActual lambda_pos.le).trans_eq (by field_simp [lambda_pos.ne'])
  have hTimeDiff:|((ell q L n+Real.log hStar-Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))-
      (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+SourceSectionDelayPrimitive.Q entryU)/lambda)-
      ((ell q L n+Real.log hStar-Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))-
      (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v))/lambda)|≤errQ:=by
    convert! hQdiv using 1
    congr 1
    ring
  exact (abs_sub_le S _ _).trans (add_le_add hTimePaid hTimeDiff)

end EulerLean.Patch.OriginalReceiverLogCoefficient
