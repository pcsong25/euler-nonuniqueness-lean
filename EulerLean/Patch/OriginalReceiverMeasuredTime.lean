import EulerLean.Patch.OriginalReceiverLogCoefficient
import EulerLean.Patch.OriginalFirstCompactArc

/-! Actual outgoing time on the original receiving clock. The measured
arc witness and the positive signed section keep the same physical age.
The final time estimates are public; intermediate calculations remain private. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverMeasuredTime
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open CanonicalSpatialRescaling CorrectedEnergyStatic ClusterCorrectedTransport
open SourceNormalizationJetsC1 OriginalOrdinaryArcStages
open scoped ENNReal Topology

/-- The state target in the genuine full arc pays its actual section-time
error. The same measured radius and uniqueness witness are retained. -/
private theorem full_arc_time
    {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target T ta θ:ℝ} {N k:ℕ}
    {uRef uOut:ℝ→VortexState} {qSection:Circle}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hCtime:0≤Ctime) (hCstate:0<Cstate)
    (hArc:FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target T ta θ uRef uOut qSection N k Ω μ):
    let τ:=tau q L (k+1)
    let ν:=SourceNormalizationExteriorC1.components ta τ (d q L (k+1)) (μ (k+1))
    let Y:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
    ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Y sout)=8*K^2 ∧
      (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Y s)=8*K^2→s=sout) ∧
      |sout-Ta|≤Ctime*target/(4*Cstate) ∧
      |time ta τ sout/τ-(ta/τ+Ta)|≤Ctime*target/(4*Cstate):=by
  dsimp only
  obtain ⟨_,_,sout,hSo,hRadius,_,hUnique,hTime,_,hTarget,_⟩:=hArc
  let τ:=tau q L (k+1)
  let ν:=SourceNormalizationExteriorC1.components ta τ (d q L (k+1)) (μ (k+1))
  let Y:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
  let ref:=SourceArcCenteredReference.reference (Circle.exp (θ-0)) uRef
  let ρ:=SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+C)) (k+1)
  let Δ:=(‖Y 0-ref 0‖+Tplus*ρ)*Real.exp (3/cstar^2*Tplus)
  have hD:0<4*Cstate:=mul_pos (by norm_num) hCstate
  have h4:4*(Cstate*Δ)≤target:=(le_max_right _ _).trans hTarget
  have hΔ:Δ≤target/(4*Cstate):=(le_div_iff₀ hD).2 (by nlinarith only [h4])
  have hPaid:|sout-Ta|≤Ctime*target/(4*Cstate):=hTime.trans
    ((mul_le_mul_of_nonneg_left hΔ hCtime).trans_eq (by ring))
  have hEq:time ta τ sout/τ-(ta/τ+Ta)=sout-Ta:=by
    dsimp only [time]
    field_simp [show τ≠0 from (tau_pos q L (k+1)).ne']
    ring
  exact ⟨sout,hSo,hRadius,hUnique,hPaid,hEq.symm ▸ hPaid⟩

/-- Literal addition of the receiver's entry age and measured arc time.
This algebra will be applied only to the actual signed/arc outputs. -/
private theorem clock_add {τ te S sout Ta ell hStar phase delay err arc:ℝ}
    (hτ:0<τ)
    (hClock:|S-(ell+Real.log hStar-Real.log (SignedCoefficient.H phase)-delay)/lambda|≤err)
    (hArc:|sout-Ta|≤arc):
    |time (time te τ S) τ sout/τ-
      (te/τ+ell/lambda+((Real.log hStar-delay)/lambda+Ta)-
        Real.log (SignedCoefficient.H phase)/lambda)|≤err+arc:=by
  have hEq:time (time te τ S) τ sout/τ-
      (te/τ+ell/lambda+((Real.log hStar-delay)/lambda+Ta)-
        Real.log (SignedCoefficient.H phase)/lambda)=
      (S-(ell+Real.log hStar-Real.log (SignedCoefficient.H phase)-delay)/lambda)+(sout-Ta):=by
    dsimp only [time]
    field_simp [hτ.ne',lambda_pos.ne']
    ring
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add hClock hArc)

open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity MaterialCombinedGeometricStop
open OriginalMaterialDonorQuery MaterialGeometricFirstExit
open HierarchyQuietSelectedCurrentConcentrationC1 WeightedWienerSpace ReceiverFineWeightedIntegral
open ReceiverMaterialSupremum SelectedMaterialSignedGrowth
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedLowerCoordinateC1

/-- Query the genuine signed Section at its canonical first physical hit.
The original pre-entry history supplies strict earlier values; no new hit
or ready-made native clock identity is assumed. -/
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

open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open QuietHierarchyEulerParameterFamily (Parameters)
open PresectionReceiverTail PresectionDonorCoverage
open ReceiverShootingPhaseInterval CurrentWeightedDifferenceIntegral SignedCoefficient

/-- The original quantitative entry estimate and genuine full measured arc
supply the absolute outgoing clock on the same stopped histories. -/
private theorem on_prefix_with_entry {q B δ rn C ε η A Mr hStar C₀ err Csched errClock ap Cgeo Λ J Cg τStar Cphase Cres Centry entryTol errQ Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate Rp Cp Cgrow target:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err) (hStarMax:hStar≤1/16) (hErrClock:0<errClock) (hEntryTol:0≤entryTol) (hErrQ:0<errQ) (hCtime:0≤Ctime) (hCstate:0<Cstate):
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
    ∀k:ℕ,(n:ℕ)=k+1→∀(uRef:ℝ→VortexState)(qSection:Circle)(θArc TArc:ℝ),
    FullArcData q L Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate C K δ rn ap
      Rp Cp Cgrow target TArc (time te τ S) θArc uRef u qSection N k (Ω 1) (μ 1)→
    let amp:=(epsilon q L n)⁻¹*hStar*weight rate S
    let ν:=SourceNormalizationExteriorC1.components (time te τ S) τ (d q L n) (μ 1 n)
    let Y:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
    ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Y sout)=8*K^2 ∧
      (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Y s)=8*K^2→s=sout) ∧
      0<amp ∧ |amp-H phase|≤price ∧
      |time (time te τ S) τ sout/τ-
        (te/τ+ell q L n/lambda+
          ((Real.log hStar-(∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v))/lambda+Ta)-
            Real.log (H phase)/lambda)|≤
        errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price+errQ+
          Ctime*target/(4*Cstate) :=by
  filter_upwards [OriginalReceiverLogCoefficient.at_original_crossing_with_entry
    (B:=B) (ε:=ε) (η:=η) (Csched:=Csched) (ap:=ap) (Cgeo:=Cgeo) (Λ:=Λ) (J:=J)
    (Cg:=Cg) (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres) (Centry:=Centry)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hErr hStarMax hErrClock hEntryTol hErrQ] with L hClock
  intro T hT hT1 degrees hNumeric N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource hEstimate ψ n hn
  dsimp only
  intro hMacro hChart hCore hVar hOpen Horizon hH hSchedule te S hte hS hEnd hAge
    hScheduleT hScheduleE hBoxAll hCoreAll hGap hHigh hCompact hDeep
    θ ζ tol Cz ent Cstar φQ Φ G hPrefix hζ hTol hTol0 hCross hPhase hSmall
    k hnk uRef qSection θArc TArc hArc
  obtain ⟨hAmp,hModel,_,hTime⟩:=hClock hT hT1 degrees hNumeric hQuiet hTag hLower ha₀ hSource hEstimate ψ n hn
    hMacro hChart hCore hVar hOpen Horizon hH hSchedule te S hte hS hEnd hAge
    hScheduleT hScheduleE hBoxAll hCoreAll hGap hHigh hCompact hDeep
    φQ Φ G hPrefix hζ hTol hTol0 hCross hPhase hSmall
  obtain ⟨sout,hSo,hRadius,hUnique,hArcPaid,_⟩:=full_arc_time hCtime hCstate hArc
  refine ⟨sout,hSo,?_,?_,hAmp,hModel,?_⟩
  · simpa only [hnk] using hRadius
  · simpa only [hnk] using hUnique
  · exact clock_add (tau_pos q L n) hTime hArcPaid

/-- Exact computational ports of the closed404 Q-bound/payment helpers.
Their proofs and constants are unchanged; no parent visibility is changed. -/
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

/-- The genuine original Prefix supplies its fixed mStar/16 entry price.
This shooting form does not assert arbitrary vanishing inherited error. -/
private theorem on_prefix_finite_entry {q B δ rn C ε η A Mr hStar C₀ err Csched errClock errQ ap Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate Rp Cp Cgrow target:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err) (hStarMax:hStar≤1/16) (hErrClock:0<errClock) (hErrQ:0<errQ) (hCtime:0≤Ctime) (hCstate:0<Cstate):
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
    let price:=ReceiverShootingPhaseInterval.mStar/16+Cz*ζ+tol*(1+A)+err
    0≤tol→Δ S=hStar→
    (∃v∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,phase=v+(m:ℝ)*Real.pi)→price≤ReceiverShootingPhaseInterval.mStar/2→
    ∀k:ℕ,(n:ℕ)=k+1→∀(uRef:ℝ→VortexState)(qSection:Circle)(θArc TArc:ℝ),
    FullArcData q L Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate C K δ rn ap
      Rp Cp Cgrow target TArc (time te τ S) θArc uRef u qSection N k (Ω 1) (μ 1)→
    let amp:=(epsilon q L n)⁻¹*hStar*weight rate S
    let ν:=SourceNormalizationExteriorC1.components (time te τ S) τ (d q L n) (μ 1 n)
    let Y:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
    ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Y sout)=8*K^2 ∧
      (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Y s)=8*K^2→s=sout) ∧
      0<amp ∧ |amp-H phase|≤price ∧
      |time (time te τ S) τ sout/τ-
        (te/τ+ell q L n/lambda+
          ((Real.log hStar-(∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v))/lambda+Ta)-
            Real.log (H phase)/lambda)|≤
        errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price+errQ+
          Ctime*target/(4*Cstate) :=by
  obtain ⟨Cq,hCq,hQBound⟩:=exists_Q_bound
  have hCq0:0≤Cq:=zero_le_one.trans hCq
  have hEntry0:0≤ReceiverShootingPhaseInterval.mStar/16:=div_nonneg ReceiverShootingPhaseInterval.properties.1.le (by norm_num)
  filter_upwards [OriginalReceiverLogCoefficient.at_original_crossing (B:=B) (ε:=ε) (η:=η) (Csched:=Csched)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hErr hStarMax hErrClock,
    entry_Q_small (B:=B) hq hCq0 hEntry0 hErrQ] with L hClock hQPaid
  intro T hT hT1 degrees hNumeric N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource ψ n hn
  dsimp only
  intro hMacro hChart hCore hVar hOpen Horizon hH hSchedule te S hte hS hEnd hAge
    Λ θ ζ tol Cz ent Cstar φQ Φ G hPrefix hζ hTol hTol0 hCross hPhase hSmall
    k hnk uRef qSection θArc TArc hArc
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Δ:=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
  let EU:=(ReceiverMaterialSupremum.errors (epsilon q L n)
    (ReceiverMaterialSupremum.components q L (1/4) Λ te S n μ Φ G
      (OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)))).1
  have hteT:te≤T:=(le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hS)).trans hEnd
  have hTimeEntry:te∈Icc (0:ℝ) T:=⟨hte,hteT⟩
  have hEntry:|Δ 0|≤(ReceiverShootingPhaseInterval.mStar/16)*epsilon q L n:=
    hPrefix.2.2.2.2.2.2.2.2.2.2.1
  have hInit:|Δ 0|/epsilon q L n≤ReceiverShootingPhaseInterval.mStar/16:=
    (div_le_iff₀ (epsilon_pos (L_pos_of_log_eight_le hNumeric.1) q n)).2 hEntry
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
  have hEntryU:|entryU|≤(ReceiverShootingPhaseInterval.mStar/16)*epsilon q L n+|B| *ReferenceBox.width q L n:=by
    have he:entryU=Δ 0+(ActualReceiverShapeBounds.state q L n (μ 0) te).2.1:=by linarith only [hDifference0]
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add hEntry hQuietEntry)
  have hQSmallActual:|SourceSectionDelayPrimitive.Q entryU|≤lambda*errQ:=
    ((hQBound (show |entryU|≤1/16 from (hOpen te hTimeEntry).le)).trans
      (mul_le_mul_of_nonneg_left hEntryU hCq0)).trans (hQPaid n)
  have hEU:EU≤A:=(hPrefix.2.2.2.2.2.2.2.2.2.2.2 hζ hTol).1
  have hEUPrice:tol*(1+EU)≤tol*(1+A):=mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hEU) hTol0
  have hPrice:|Δ 0|/epsilon q L n+Cz*ζ+tol*(1+EU)+err≤
      ReceiverShootingPhaseInterval.mStar/16+Cz*ζ+tol*(1+A)+err:=by linarith only [hInit,hEUPrice]
  obtain ⟨hAmp,hModel,hTime⟩:=hClock hT hT1 degrees hNumeric hQuiet hTag hLower ha₀ hSource ψ n hn
    hMacro hChart hCore hVar hOpen Horizon hH hSchedule te S hte hS hEnd hAge
    φQ Φ G hPrefix hζ hTol hCross hPhase (hPrice.trans hSmall)
  have hCoeff:0≤2/(lambda*ReceiverShootingPhaseInterval.mStar):=
    div_nonneg (by norm_num) (mul_pos lambda_pos ReceiverShootingPhaseInterval.properties.1).le
  have hTimePaid:=hTime.trans (add_le_add (le_refl errClock) (mul_le_mul_of_nonneg_left hPrice hCoeff))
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
  have hTimeNoQ:|S-(ell q L n+Real.log hStar-Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))-
      (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v))/lambda|≤
      errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*
        (ReceiverShootingPhaseInterval.mStar/16+Cz*ζ+tol*(1+A)+err)+errQ:=
    (abs_sub_le S _ _).trans (add_le_add hTimePaid hTimeDiff)
  obtain ⟨sout,hSo,hRadius,hUnique,hArcPaid,_⟩:=full_arc_time hCtime hCstate hArc
  refine ⟨sout,hSo,?_,?_,hAmp,hModel.trans hPrice,?_⟩
  · simpa only [hnk] using hRadius
  · simpa only [hnk] using hUnique
  · exact clock_add (tau_pos q L n) hTimeNoQ hArcPaid

/-- The fixed inherited shooting allowance leaves strict room in the
source's one-eighth clock criterion. This is not a vanishing entry claim. -/
private theorem finite_clock_budget {price rem:ℝ}
    (hPrice:price≤ReceiverShootingPhaseInterval.mStar/8) (hRem:rem≤1/32):
    rem+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price<1/8:=by
  have hm:=ReceiverShootingPhaseInterval.properties.1
  have hCoeff:0≤2/(lambda*ReceiverShootingPhaseInterval.mStar):=
    div_nonneg (by norm_num) (mul_pos lambda_pos hm).le
  have hLambda:(8:ℝ)/3<lambda:=by
    dsimp only [lambda]
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  have hInv:(1:ℝ)/(4*lambda)<3/32:=(div_lt_iff₀ (mul_pos (by norm_num) lambda_pos)).2 (by
    nlinarith only [hLambda])
  calc
    _≤1/32+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(ReceiverShootingPhaseInterval.mStar/8):=
      add_le_add hRem (mul_le_mul_of_nonneg_left hPrice hCoeff)
    _=1/32+1/(4*lambda):=by field_simp [lambda_pos.ne',hm.ne'];ring
    _<1/8:=by linarith only [hInv]

/-- A true dormant prehistory followed by the actual signed Section bound,
with the quiet width price, supplies the strict derivative-domain guard. -/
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

open OriginalFirstCompactArc HierarchySourceArcOutgoingInheritedDataUniformC1

/-- The genuine signed Section and full ArcData are queried at the SAME
canonical physical hit. The fixed inherited shooting price stays literal. -/
private theorem on_section_finite_entry
    {q B δ rn C ε η A Mr hStar C₀ err Csched errClock errQ ap Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate
      Rp Cp Cgrow target:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err)
    (hStarMax:hStar≤1/32) (hErrClock:0<errClock) (hErrQ:0<errQ)
    (hTplus:0≤Tplus) (hCtime:0≤Ctime) (hCstate:0<Cstate):
    ∀ᶠL:ℝ in atTop,∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀{K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    ∀(ψ:ℝ)(k:ℕ),k+1<N→
    let n:=k+1
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    ∀(te ent V θ ζ tol Cz Cboot Λ bound rateBound c Cfr sEnt:ℝ)(φQ:ℝ→ℝ),
    0≤te→0≤ent→time te τ V≤1→te/τ≤1→te/τ+V≤Csched*(1+ell q L n)→
    (∀t∈Icc (0:ℝ) te,|physicalDifference q L n μ t|≤hStar/2)→
    Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound
      N n Ω μ μ₀ u φQ→
    ∀(uRef:ℝ→VortexState)(qSection:Circle),
    let ta:=firstTime (physicalDifference q L n μ) hStar
    ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate K
      Rp Cp Cgrow target ta N k Ω μ μ₀ uRef u qSection→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cboot))→0≤tol→
    (∃x∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi)→
    let price:=ReceiverShootingPhaseInterval.mStar/16+Cz*ζ+tol*(1+A)+err
    price≤ReceiverShootingPhaseInterval.mStar/2→
    ∃v∈Ioo ent V,time te τ v=ta ∧
      let ν:=SourceNormalizationExteriorC1.components ta τ (d q L n) (μ 1 n)
      let Y:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
      ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Y sout)=8*K^2 ∧
        (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Y s)=8*K^2→s=sout) ∧
        |time ta τ sout/τ-
          (te/τ+ell q L n/lambda+
            ((Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda+Ta)-
              Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)|≤
          errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price+errQ+
            Ctime*target/(4*Cstate):=by
  have hStar16:hStar≤1/16:=by linarith only [hStarMax]
  filter_upwards [on_prefix_finite_entry (B:=B) (ε:=ε) (η:=η) (Csched:=Csched) (ap:=ap)
    (Tplus:=Tplus) (Ta:=Ta) (b:=b) (δarc:=δarc) (cstar:=cstar) (CgeoArc:=CgeoArc) (CArc:=CArc)
    (Rp:=Rp) (Cp:=Cp) (Cgrow:=Cgrow) (target:=target)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hErr hStar16 hErrClock hErrQ hCtime hCstate,
    ReferenceBox.eventually_all_small (B:=|B|) (ε:=1/32) hq (abs_nonneg B) (by norm_num)] with L hFinite hWidth
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource ψ k hk
  dsimp only
  intro te ent V θ ζ tol Cz Cboot Λ bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hPre hSection uRef qSection hArcData hζ hTol hTol0 hPhase hSmall
  let n:=k+1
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
  have hArcAt:ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate K
      Rp Cp Cgrow target T N k Ω μ μ₀ uRef u qSection:=by
    rw [hTta]
    exact hArcData
  obtain ⟨_,_,_,_,hMacro,_,ΦArc,_,_,hFull⟩:=hArcAt
  have hTH:T≤time T τ Tplus:=le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hTplus)
  have hMacroT:∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t)))
      (fun _ t=>TransportedCanonicalReference.reference 1 (Ω 1) t+(R L j:Plane)) t≤δ*R L j:=by
    intro t ht j hj
    exact (hMacro t ⟨ht.1,ht.2.trans hTH⟩ j hj).le.trans
      (half_le_self (mul_nonneg hδ.le (R_pos L j).le))
  have hLow (t:ℝ)(ht:t∈Icc (0:ℝ) T):=hWeak t ht (Fin.last n)
  have hChart:∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox:=
    fun t ht=>(hLow t ht).2.2.2
  have hCore:=fun t ht=>(hLow t ht).1
  have hVar:=fun t ht=>(hLow t ht).2.2.1
  let nf:Fin (N+1):=⟨n,Nat.lt_succ_of_lt hk⟩
  have hShapes:=ActualReceiverShapeBounds.on_original_history hq hδ hδmax hrn hrnmax hC hT hT1
    degrees hNum hQuiet hTag hLower ψ nf hk hMacroT hChart hCore hVar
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
  obtain ⟨sout,hSo,hRadius,hUnique,_,_,hClock⟩:=hFinite hT hT1 degrees hNum hQuiet hTag hLower
    ha₀ hSource ψ nf hk hMacroT hChart hCore hVar hOpen (te/τ+V) hHorizon hSchedule
    te v hte (hEnt.trans_lt hv.1).le le_rfl hAge φQ Φ G hPrefix hζ hTol hTol0 hMatCross hPhase hSmall
      k rfl uRef qSection (ΦArc T) (time T τ Tplus) hFull
  refine ⟨v,hv,hTime,sout,hSo,?_,?_,?_⟩
  · rw [←hTime]
    exact hRadius
  · rw [←hTime]
    exact hUnique
  · rw [←hTime]
    exact hClock

/-- The same actual Section and measured arc with a genuinely supplied
arbitrary inherited tolerance; no fixed shooting allowance is hidden. -/
private theorem on_section_with_entry
    {q B δ rn C ε η A Mr hStar C₀ err Csched errClock errQ ap Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate
      Rp Cp Cgrow target Cgeo Λ J Cg τStar Cphase Cres Centry entryTol:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err)
    (hStarMax:hStar≤1/32) (hErrClock:0<errClock) (hErrQ:0<errQ)
    (hTplus:0≤Tplus) (hCtime:0≤Ctime) (hCstate:0<Cstate) (hEntryTol:0≤entryTol):
    ∀ᶠL:ℝ in atTop,∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀{K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo C Λ J Cg τStar Cphase Cres Centry Csched entryTol N p u eQ eT→
    ∀(ψ:ℝ)(k:ℕ),k+1<N→
    let n:=k+1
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
    (∀t∈Icc (0:ℝ) te,|physicalDifference q L n μ t|≤hStar/2)→
    Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound
      N n Ω μ μ₀ u φQ→
    ∀(uRef:ℝ→VortexState)(qSection:Circle),
    let ta:=firstTime (physicalDifference q L n μ) hStar
    ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate K
      Rp Cp Cgrow target ta N k Ω μ μ₀ uRef u qSection→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cboot))→0≤tol→
    (∃x∈Icc ReceiverShootingPhaseInterval.psiMinus ReceiverShootingPhaseInterval.psiPlus,
      ∃m:ℤ,MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi)→
    let price:=entryTol+Cz*ζ+tol*(1+A)+err
    price≤ReceiverShootingPhaseInterval.mStar/2→
    ∃v∈Ioo ent V,time te τ v=ta ∧
      let ν:=SourceNormalizationExteriorC1.components ta τ (d q L n) (μ 1 n)
      let Y:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
      ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Y sout)=8*K^2 ∧
        (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Y s)=8*K^2→s=sout) ∧
        |time ta τ sout/τ-
          (te/τ+ell q L n/lambda+
            ((Real.log hStar-(∫x in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD x))/lambda+Ta)-
              Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)|≤
          errClock+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*price+errQ+
            Ctime*target/(4*Cstate):=by
  have hStar16:hStar≤1/16:=by linarith only [hStarMax]
  filter_upwards [on_prefix_with_entry (B:=B) (ε:=ε) (η:=η) (Csched:=Csched) (ap:=ap)
    (Tplus:=Tplus) (Ta:=Ta) (b:=b) (δarc:=δarc) (cstar:=cstar) (CgeoArc:=CgeoArc) (CArc:=CArc)
    (Rp:=Rp) (Cp:=Cp) (Cgrow:=Cgrow) (target:=target)
    (Cgeo:=Cgeo) (Λ:=Λ) (J:=J) (Cg:=Cg) (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres) (Centry:=Centry)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hErr hStar16 hErrClock hEntryTol hErrQ hCtime hCstate,
    ReferenceBox.eventually_all_small (B:=|B|) (ε:=1/32) hq (abs_nonneg B) (by norm_num)] with L hFinite hWidth
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource hEstimate ψ k hk
  dsimp only
  intro te ent V θ ζ tol Cz Cboot bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hScheduleT hScheduleE hCompact hDeep hPre hSection uRef qSection hArcData hζ hTol hTol0 hPhase hSmall
  let n:=k+1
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
  have hArcAt:ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate K
      Rp Cp Cgrow target T N k Ω μ μ₀ uRef u qSection:=by
    rw [hTta]
    exact hArcData
  obtain ⟨_,_,hHigher,_,hMacro,_,ΦArc,_,_,hFull⟩:=hArcAt
  have hTH:T≤time T τ Tplus:=le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hTplus)
  have hMacroT:∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t)))
      (fun _ t=>TransportedCanonicalReference.reference 1 (Ω 1) t+(R L j:Plane)) t≤δ*R L j:=by
    intro t ht j hj
    exact (hMacro t ⟨ht.1,ht.2.trans hTH⟩ j hj).le.trans
      (half_le_self (mul_nonneg hδ.le (R_pos L j).le))
  have hLow (t:ℝ)(ht:t∈Icc (0:ℝ) T):=hWeak t ht (Fin.last n)
  have hChart:∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox:=
    fun t ht=>(hLow t ht).2.2.2
  have hCore:=fun t ht=>(hLow t ht).1
  have hVar:=fun t ht=>(hLow t ht).2.2.1
  let nf:Fin (N+1):=⟨n,Nat.lt_succ_of_lt hk⟩
  have hShapes:=ActualReceiverShapeBounds.on_original_history hq hδ hδmax hrn hrnmax hC hT hT1
    degrees hNum hQuiet hTag hLower ψ nf hk hMacroT hChart hCore hVar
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
    (hHigher t ⟨ht.1,ht.2.trans hTH⟩ j hj ((Nat.lt_succ_self k).trans hnj)).2 i l hil
  have hHigh (t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:ℕ)(hj:j≤N)(hnj:n<j):
      SourceSupportRadiusContinuity.rawRadius (μ₀ j)
        (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))) (centers (μ 1 j)) t≤d q L j*(ap/64):=
    (hHigher t ⟨ht.1,ht.2.trans hTH⟩ j hj ((Nat.lt_succ_self k).trans hnj)).1
  obtain ⟨sout,hSo,hRadius,hUnique,_,_,hClock⟩:=hFinite hT hT1 degrees hNum hQuiet hTag hLower
    ha₀ hSource hEstimate ψ nf hk hMacroT hChart hCore hVar hOpen (te/τ+V) hHorizon hSchedule
    te v hte (hEnt.trans_lt hv.1).le le_rfl hAge
    hScheduleTc hScheduleE hBoxAll hCoreAll hGap hHigh hCompact hDeep φQ Φ G hPrefix hζ hTol hTol0 hMatCross hPhase hSmall
      k rfl uRef qSection (ΦArc T) (time T τ Tplus) hFull
  refine ⟨v,hv,hTime,sout,hSo,?_,?_,?_⟩
  · rw [←hTime]
    exact hRadius
  · rw [←hTime]
    exact hUnique
  · rw [←hTime]
    exact hClock

/-- One positive numerical allowance pays the entry, residual, analytic,
Q and measured-arc prices. It is fixed before any finite history. -/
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

/-- Arbitrary accuracy on the SAME original Section and ArcData when
its genuine inherited estimate is available at the selected allowance.
Every numerical choice precedes the eventual scale and all cutoffs. -/
theorem for_accuracy
    {q B δ rn C ε η A Mr hStar C₀ Csched ap Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate
      Rp Cp Cgrow Cgeo Λ J Cg τStar Cphase Cres Centry Cboot accuracy:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀)
    (hStarMax:hStar≤1/32)
    (hTplus:0≤Tplus) (hCtime:0≤Ctime) (hCstate:0<Cstate) (hBoot:0≤Cboot) (hAccuracy:0<accuracy):
    ∃σ>0,σ≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cboot)) ∧
    ∀ᶠL:ℝ in atTop,∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀{K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    SelectedInheritedReceiverEstimate.StoppedEstimate q L B δ rn ap K Cgeo C Λ J Cg τStar Cphase Cres Centry Csched σ N p u eQ eT→
    ∀(ψ:ℝ)(k:ℕ),k+1<N→
    let n:=k+1
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    ∀(te ent V θ ζ tol Cz bound rateBound c Cfr sEnt:ℝ)(φQ:ℝ→ℝ),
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
    1≤Cz→0≤tol→tol≤σ→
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
          (2/(lambda*ReceiverShootingPhaseInterval.mStar))*(Cz*ζ)+accuracy :=by
  obtain ⟨σ,hσ,hσTol,hσSmall,hBudget⟩:=exists_accuracy_budget hA hBoot hCtime hCstate hAccuracy
  refine ⟨σ,hσ,hσTol,?_⟩
  filter_upwards [on_section_with_entry (B:=B) (ε:=ε) (η:=η) (Csched:=Csched) (ap:=ap)
    (Tplus:=Tplus) (Ta:=Ta) (b:=b) (δarc:=δarc) (cstar:=cstar) (CgeoArc:=CgeoArc) (CArc:=CArc)
    (Rp:=Rp) (Cp:=Cp) (Cgrow:=Cgrow) (target:=σ) (entryTol:=σ) (err:=σ) (errClock:=σ) (errQ:=σ)
    (Cgeo:=Cgeo) (Λ:=Λ) (J:=J) (Cg:=Cg) (τStar:=τStar) (Cphase:=Cphase) (Cres:=Cres) (Centry:=Centry)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hσ hStarMax hσ hσ hTplus hCtime hCstate hσ.le] with L hClock
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource hEstimate ψ k hk
  dsimp only
  intro te ent V θ ζ tol Cz bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hScheduleT hScheduleE hCompact hDeep hPre hSection uRef qSection hArcData hζ hCz hTol0 hTolσ hPhase
  have hm:=ReceiverShootingPhaseInterval.properties.1
  have hCzPos:0<Cz:=zero_lt_one.trans_le hCz
  have hZ:Cz*ζ≤ReceiverShootingPhaseInterval.mStar/32:=by
    have hZ':ζ*(32*Cz)≤ReceiverShootingPhaseInterval.mStar:=
      (le_div_iff₀ (mul_pos (by norm_num) hCzPos)).mp hζ
    nlinarith only [hZ']
  have hExtra:σ+tol*(1+A)+σ≤σ*(3+A):=by
    have ht:=mul_le_mul_of_nonneg_right hTolσ (show 0≤1+A by linarith only [hA])
    nlinarith only [ht]
  have hSmall:σ+Cz*ζ+tol*(1+A)+σ≤ReceiverShootingPhaseInterval.mStar/2:=by
    linarith only [hExtra,hσSmall,hZ,hm]
  obtain ⟨v,hv,hTime,sout,hSo,hRadius,hUnique,hTimeBound⟩:=hClock degrees hNum hQuiet hTag hLower
    ha₀ hSource hEstimate ψ k hk te ent V θ ζ tol Cz Cboot bound rateBound c Cfr sEnt φQ
    hte hEnt hDeadline hAge hSchedule hScheduleT hScheduleE hCompact hDeep hPre hSection uRef qSection hArcData
      hζ (hTolσ.trans hσTol) hTol0 hPhase hSmall
  refine ⟨v,hv,hTime,sout,hSo,hRadius,hUnique,hTimeBound.trans ?_⟩
  have hCoeff:0≤2/(lambda*ReceiverShootingPhaseInterval.mStar):=
    div_nonneg (by norm_num) (mul_pos lambda_pos hm).le
  have hPaid:σ+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(σ+tol*(1+A)+σ)+σ+
      Ctime*σ/(4*Cstate)≤accuracy:=by
    have hMul:=mul_le_mul_of_nonneg_left hExtra hCoeff
    nlinarith only [hMul,hBudget]
  calc
    _=(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(Cz*ζ)+
      (σ+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(σ+tol*(1+A)+σ)+σ+
        Ctime*σ/(4*Cstate)):=by ring
    _≤_:=add_le_add le_rfl hPaid

/-- Direct finite-shooting time criterion on the original Section and arc.
It uses the actually proved fixed mStar/16 entry, not a vanishing substitute. -/
theorem for_shooting
    {q B δ rn C ε η A Mr hStar C₀ Csched ap Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate
      Rp Cp Cgrow Cboot:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀)
    (hStarMax:hStar≤1/32)
    (hTplus:0≤Tplus) (hCtime:0≤Ctime) (hCstate:0<Cstate) (hBoot:0≤Cboot):
    ∃σ>0,σ≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cboot)) ∧
    ∀ᶠL:ℝ in atTop,∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀{K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    ∀(ψ:ℝ)(k:ℕ),k+1<N→
    let n:=k+1
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    ∀(te ent V θ ζ tol Cz Λ bound rateBound c Cfr sEnt:ℝ)(φQ:ℝ→ℝ),
    0≤te→0≤ent→time te τ V≤1→te/τ≤1→te/τ+V≤Csched*(1+ell q L n)→
    (∀t∈Icc (0:ℝ) te,|physicalDifference q L n μ t|≤hStar/2)→
    Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound
      N n Ω μ μ₀ u φQ→
    ∀(uRef:ℝ→VortexState)(qSection:Circle),
    let ta:=firstTime (physicalDifference q L n μ) hStar
    ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar CgeoArc CArc Ctime Cstate K
      Rp Cp Cgrow σ ta N k Ω μ μ₀ uRef u qSection→
    ζ≤ReceiverShootingPhaseInterval.mStar/(1024*Cz)→
    1≤Cz→0≤tol→tol≤σ→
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
              Real.log (H (MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ))/lambda)|<
          7/128 :=by
  obtain ⟨σ,hσ,hσTol,hσSmall,hBudget⟩:=exists_accuracy_budget hA hBoot hCtime hCstate (by norm_num : (0:ℝ)<1/1024)
  refine ⟨σ,hσ,hσTol,?_⟩
  filter_upwards [on_section_finite_entry (B:=B) (ε:=ε) (η:=η) (Csched:=Csched) (ap:=ap)
    (Tplus:=Tplus) (Ta:=Ta) (b:=b) (δarc:=δarc) (cstar:=cstar) (CgeoArc:=CgeoArc) (CArc:=CArc)
    (Rp:=Rp) (Cp:=Cp) (Cgrow:=Cgrow) (target:=σ) (err:=σ) (errClock:=σ) (errQ:=σ)
    hq hδ hδmax hrn hrnmax hC hA hMr hh hC₀ hσ hStarMax hσ hσ hTplus hCtime hCstate] with L hClock
  intro degrees hNum N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource ψ k hk
  dsimp only
  intro te ent V θ ζ tol Cz Λ bound rateBound c Cfr sEnt φQ hte hEnt hDeadline hAge hSchedule
    hPre hSection uRef qSection hArcData hζ hCz hTol0 hTolσ hPhase
  have hm:=ReceiverShootingPhaseInterval.properties.1
  have hCzPos:0<Cz:=zero_lt_one.trans_le hCz
  have hZ:Cz*ζ≤ReceiverShootingPhaseInterval.mStar/1024:=by
    have hZ':ζ*(1024*Cz)≤ReceiverShootingPhaseInterval.mStar:=
      (le_div_iff₀ (mul_pos (by norm_num) hCzPos)).mp hζ
    nlinarith only [hZ']
  have hζ32:ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz):=
    (le_div_iff₀ (mul_pos (by norm_num) hCzPos)).2 (by nlinarith only [hZ,hm])
  have hExtra:tol*(1+A)+σ≤σ*(3+A):=by
    have ht:=mul_le_mul_of_nonneg_right hTolσ (show 0≤1+A by linarith only [hA])
    nlinarith only [ht,hσ]
  have hPrice:ReceiverShootingPhaseInterval.mStar/16+Cz*ζ+tol*(1+A)+σ≤
      ReceiverShootingPhaseInterval.mStar/8:=by linarith only [hZ,hExtra,hσSmall,hm]
  have hSmall:ReceiverShootingPhaseInterval.mStar/16+Cz*ζ+tol*(1+A)+σ≤
      ReceiverShootingPhaseInterval.mStar/2:=hPrice.trans (by linarith only [hm])
  obtain ⟨v,hv,hTime,sout,hSo,hRadius,hUnique,hTimeBound⟩:=hClock degrees hNum hQuiet hTag hLower
    ha₀ hSource ψ k hk te ent V θ ζ tol Cz Cboot Λ bound rateBound c Cfr sEnt φQ
    hte hEnt hDeadline hAge hSchedule hPre hSection uRef qSection hArcData
      hζ32 (hTolσ.trans hσTol) hTol0 hPhase hSmall
  have hCoeff:0≤2/(lambda*ReceiverShootingPhaseInterval.mStar):=
    div_nonneg (by norm_num) (mul_pos lambda_pos hm).le
  have hResid:tol*(1+A)+σ≤σ+σ*(1+A)+σ:=by
    have ht:=mul_le_mul_of_nonneg_right hTolσ (show 0≤1+A by linarith only [hA])
    linarith only [ht,hσ]
  have hRem:σ+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(tol*(1+A)+σ)+σ+
      Ctime*σ/(4*Cstate)≤1/1024:=by
    have hMul:=mul_le_mul_of_nonneg_left hResid hCoeff
    linarith only [hBudget,hMul]
  have hLambda:(8:ℝ)/3<lambda:=by
    dsimp only [lambda]
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  have hInv:(65:ℝ)/(512*lambda)<55/1024:=
    (div_lt_iff₀ (mul_pos (by norm_num) lambda_pos)).2 (by nlinarith only [hLambda])
  have hConst:(2/(lambda*ReceiverShootingPhaseInterval.mStar))*
      (ReceiverShootingPhaseInterval.mStar/16+ReceiverShootingPhaseInterval.mStar/1024)+1/1024<7/128:=by
    have he:(2/(lambda*ReceiverShootingPhaseInterval.mStar))*
        (ReceiverShootingPhaseInterval.mStar/16+ReceiverShootingPhaseInterval.mStar/1024)=65/(512*lambda):=by
      field_simp [lambda_pos.ne',hm.ne']
      ring
    rw [he]
    linarith only [hInv]
  refine ⟨v,hv,hTime,sout,hSo,hRadius,hUnique,hTimeBound.trans_lt ?_⟩
  calc
    _=(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(ReceiverShootingPhaseInterval.mStar/16+Cz*ζ)+
      (σ+(2/(lambda*ReceiverShootingPhaseInterval.mStar))*(tol*(1+A)+σ)+σ+
        Ctime*σ/(4*Cstate)):=by ring
    _≤(2/(lambda*ReceiverShootingPhaseInterval.mStar))*
        (ReceiverShootingPhaseInterval.mStar/16+ReceiverShootingPhaseInterval.mStar/1024)+1/1024:=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hZ) hCoeff) hRem
    _<7/128:=hConst

end EulerLean.Patch.OriginalReceiverMeasuredTime
