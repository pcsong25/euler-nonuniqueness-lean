import EulerLean.Patch.OriginalOrdinaryDonorContinuation
import EulerLean.Patch.OriginalOrdinaryArcPastCoverage
import EulerLean.Patch.CanonicalClusterExteriorReferenceRestrictionC1

/-! One original measured ordinary section, on every earlier physical horizon.
The initial arc is an actual past history; no normalized age is restarted. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryDonorHistory
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 PresectionReceiverTail PresectionDonorCoverage
open QuietHierarchyEulerParameterFamily (Parameters)
open MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open OriginalOrdinaryArcStages
open scoped ENNReal Topology

/-- Genuine raw cores supply historical compactness without a bound on
cstar. The original arc tube and its actual diameter remain literal. -/
theorem compact_from_raw_core {q L B ap C δarc ta S Tplus : ℝ}
    {N j : ℕ} {hq₀ : 1<q}
    (hEnd : time ta (Scales.tau q L j) S ≤ 1)
    (hta : 0≤ta) (hS : S∈Icc (0:ℝ) Tplus) (hap : 0≤ap) (hapmax : ap≤1/2)
    (hC : 2≤C) (hδarc : 0≤δarc) (hj : j≤N)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) (uRef : ℝ→VortexState) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let d := Scales.d q L j
    let τ := Scales.tau q L j
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ j)
    let Y := fun s i=>centers ν i s-SourceRigidResidual.mean (fun l=>centers ν l s)
    (∀y:Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
      (fun t=>centralState (uRef t).1 (uRef t).2))≤2*δarc → ∀i l,‖y i-y l‖≤2*C) →
    (∀s∈Icc (0:ℝ) S,Metric.infDist (Y s) (SourceArcSetGeometry.arcSet Tplus
      (fun t=>centralState (uRef t).1 (uRef t).2))≤δarc/2) →
    (∀t∈Icc (0:ℝ) ta,HierarchySourceCurrentWeightedDefectC1.axes q L j μ t∈SourceQuietChartClosure.sourceBox) →
    (∀t∈Icc (0:ℝ) (time ta τ S),
      SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j)) t≤d*(ap/64)) →
    CompactThrough q L C (time ta τ S) j μ := by
  dsimp only
  intro hGeometry hTube hBox hCore
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  have hd := Scales.d_pos q L j
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hΩ h1 hTop
    (μ j) (μ₀ j) (hTr j) (fun i=>(hProps j hj i).1) (fun i=>(hProps j hj i).2.1)
    (fun i=>(hProps j hj i).2.2.1) (fun i=>(hProps j hj i).2.2.2.1)
    (fun i=>(hProps j hj i).2.2.2.2.1) (fun i=>(hProps j hj i).2.2.2.2.2) (Scales.R L j:Plane)
  have hSupport (t:ℝ) (ht:t∈Icc (0:ℝ) (time ta (Scales.tau q L j) S)) (i:Fin 4) :
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ j i t)) (Scales.d q L j)→μ j i t x=0 := by
    have hh := ((hReg.2.2.2.2.1 t ⟨ht.1,ht.2.trans hEnd⟩ _
      (mul_nonneg hd.le (div_nonneg hap (by norm_num)))).mp (hCore t ht)) i
    filter_upwards [hh] with x hx hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_closedBall
      (mul_le_of_le_one_right hd.le (by linarith only [hapmax] : ap/64≤1)) hin))
  exact PresectionDonorCoverage.through_arc hC hδarc hta hS hj hEnd p v hTag ψ uRef
    hGeometry hTube hBox hSupport

/-- Restrict actual original impulse dynamics to the physical prefix,
without resetting the entry value, rate, or total elapsed time. -/
theorem full_age_horizon {T H q L δ Tplus Cgeometry K ta sout S : ℝ} {N k:ℕ}
    (hH : 0≤H) (hHT : H≤T)
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (h : FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ) :
    FullAgeImpulseData H q L δ Tplus Cgeometry K ta sout S N k Ω μ := by
  obtain ⟨hEntry,hRate,⟨hDyn,hGrowth⟩,hBound⟩ := h
  obtain ⟨hField,hAC,hC1,hCont,hL1,hMom,hJet,hFTC⟩ := hDyn
  have hi : Icc (0:ℝ) H⊆Icc 0 T := Icc_subset_Icc le_rfl hHT
  have hu : uIcc (0:ℝ) H⊆uIcc 0 T := by
    simpa only [uIcc_of_le hH,uIcc_of_le (hH.trans hHT)] using hi
  refine ⟨hEntry,?_,⟨?_,hGrowth⟩,hBound⟩
  · intro σ hσ ht
    exact hRate σ hσ ⟨ht.1,ht.2.trans_le hHT⟩
  · exact ⟨fun t ht=>hField t (hi ht),hAC.mono hu,
      hC1.mono (Ioo_subset_Ioo le_rfl hHT),hCont.mono hi,
      hL1.mono_measure (Measure.restrict_mono hi le_rfl),fun t ht=>hMom t (hi ht),
      fun t ht=>hJet t ⟨ht.1,ht.2.trans_le hHT⟩,fun t ht=>hFTC t (hi ht)⟩

/-- The actual anchored exterior path agrees on a shorter physical
horizon. Both stage and full-age packets keep the same original entry. -/
theorem outgoing_on_prefix
    {q L B δ Tplus Cgeometry K T H ta sout S U rn ap Rp Cp Cg E:ℝ}
    {N k:ℕ} {hq₀:1<q}
    (hH:0<H) (hHT:H≤T) (hT:T≤1) (hta:0≤ta) (hsout:0≤sout)
    (hU:0≤U) (hUS:U≤S) (hK:1≤K) (hE:0<E) (hk:k+1≤N)
    (hEnd:time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*U≤H)
    (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ)
    (u:ℝ→VortexState) (rot:Circle) :
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let te:=time ta (Scales.tau q L (k+1)) sout
    OutgoingStageData q L T te S rn ap Rp Cp Cg K E N (k+1) (e ψ).vorticity μ u rot →
    FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k (e ψ).vorticity μ →
    OutgoingStageData q L H te U rn ap Rp Cp Cg K E N (k+1) (e ψ).vorticity μ u rot ∧
    FullAgeImpulseData H q L δ Tplus Cgeometry K ta sout U N k (e ψ).vorticity μ := by
  dsimp only
  intro hStage hAge
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let te:=time ta (Scales.tau q L (k+1)) sout
  have hτ:=Scales.tau_pos q L (k+1)
  have hte:0≤te:=add_nonneg hta (mul_nonneg hτ.le hsout)
  have hteH:te≤H:=(le_add_of_nonneg_right (mul_nonneg hτ.le hU)).trans hEnd
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hProps,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hRefH:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix
    hH (hHT.trans hT) hFlow hΩ h1 hTop (Scales.Gamma q L (k+1)) (μ (k+1)) (μ₀ (k+1))
    (hTr (k+1)) (fun i=>(hProps (k+1) hk i).1) (fun i=>(hProps (k+1) hk i).2.1)
    (fun i=>(hProps (k+1) hk i).2.2.2.2.1) (fun i=>(hProps (k+1) hk i).2.2.2.2.2) ⟨hte,hteH⟩
  have hRefT:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix
    (hH.trans_le hHT) hT hFlow hΩ h1 hTop (Scales.Gamma q L (k+1)) (μ (k+1)) (μ₀ (k+1))
    (hTr (k+1)) (fun i=>(hProps (k+1) hk i).1) (fun i=>(hProps (k+1) hk i).2.1)
    (fun i=>(hProps (k+1) hk i).2.2.2.2.1) (fun i=>(hProps (k+1) hk i).2.2.2.2.2) ⟨hte,hteH.trans hHT⟩
  have hCg:0≤Cg:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGrow,_,_⟩:=hStage
    have hh:=(hGrow 0 ⟨le_rfl,hU.trans hUS⟩).1
    simp only [mul_zero,add_zero] at hh
    exact nonneg_of_mul_nonneg_left ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hh) hE
  refine ⟨OutgoingStageRestriction.restrict_stage hU hUS hHT hEnd hK hCg hE.le ?_ hStage,?_⟩
  · intro t ht
    exact (hRefH t ⟨hte.trans ht.1,ht.2⟩).trans
      (hRefT t ⟨hte.trans ht.1,ht.2.trans hHT⟩).symm
  · exact full_age_horizon hH.le hHT
      (OriginalOrdinaryDonorContinuation.closed_outgoing_packet hU hUS hK hE
        (hEnd.trans hHT) hStage hAge).2

open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchySourceArcOutgoingInheritedDataUniformC1

/-- A fixed original entry and coupled initial arc determine ONE measured
section before every tested horizon. Later tests use only macro and OTHER
indices; the donor own outgoing stop is derived. -/
theorem on_original_histories
    {q L B δ rn ap C Ccover ε η ta Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K hStar
      Rpair Cpair Cgrowth threshold target : ℝ} {N k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64)
    (hC : 1 ≤ C) (hta : 0 < ta) (hTplus : 0 ≤ Tplus)
    (hArcOne : ta+Scales.tau q L (k+1)*Tplus ≤ 1) (hk : k+1 < N)
    (hbTa : b < Ta) (hTaB : Ta+b < Tplus) (hK : 16 ≤ K)
    (hRp : 0 < Rpair) (hRap : Rpair ≤ ap/64)
    (hCcover : 2≤Ccover) (hδarc : 0≤δarc) (hCg : 0≤Cgeometry) (hCgC : Cgeometry≤Ccover)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    (uRef uOut : ℝ → VortexState) (qSection : Circle)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
      (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ))
    (hQuiet : QuietData q L B δ rn C N eQ p)
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT)
    (hLower : LowerMatchingData q L B N p uOut eQ eT) (ψ : ℝ)
    (Φ : ℝ → ℝ)
    (hSmall : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
      SelectedTriggeredLevelErrorSmallHelper.stateError q L B
        (HierarchySourceActionIntegralC1.actionConstant (2*C))
        (HierarchySourceStableBoundC1.stableConstant (2*C))
        (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ threshold) :
    let n := k+1
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let Aend := ta+τ*Tplus
    let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K hStar δ
      rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (eT ψ).vorticity (μ 1) →
    InheritedData q L n (μ 1 n) ta C →
    (∀ t ∈ Icc (0:ℝ) Aend,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,core n t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) ta,(∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    (∀ t ∈ Icc (0:ℝ) Aend,∀ j ≤ N,j≠n →
      OriginalStageSeparation.StageBounds q L rn ap j (μ 1 j) (core j t) t) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
        (Φ t,offset q L n (μ 1) t))) →
    unstable q L n (μ 1) ta-unstable q L n (μ 0) ta=hStar →
    let Full := fun T=>FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rpair Cpair Cgrowth target T ta (Φ ta) uRef uOut qSection N k (eT ψ).vorticity (μ 1)
    let Weak := fun t=>core n t ≤ d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
      d*(ap/2) ≤ ‖centers (μ 1 n) i t-centers (μ 1 n) l t‖
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ 1 n)
    let Yc := fun s i=>centers ν i s-SourceRigidResidual.mean (fun l=>centers ν l s)
    let ref := SourceArcCenteredReference.reference (Circle.exp (Φ ta-0)) uRef
    let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+C)) n
    let Δ := (‖Yc 0-ref 0‖+Tplus*ρ)*Real.exp (3/cstar^2*Tplus)
    let E := max ((Scales.eta q L n)^2) (4*(Cstate*Δ))
    Full Aend → (∀t∈Icc (0:ℝ) Aend,Weak t) →
    (∀y:Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
      (fun t=>centralState (uRef t).1 (uRef t).2))≤2*δarc → ∀i l,‖y i-y l‖≤2*Ccover) →
    Full Aend ∧
    ∃sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=8*K^2 ∧
      let te:=time ta τ sout
      CompactThrough q L Ccover te n (μ 1) ∧
      ∀H:ℝ,0<H→H≤1→
      (∀t∈Icc (0:ℝ) H,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
        (fun _ t=>Z t+(Scales.R L j:Plane)) t≤δ*Scales.R L j) →
      (∀t∈Icc (0:ℝ) H,∀j≤N,j≠n →
        OriginalStageSeparation.StageBounds q L rn ap j (μ 1 j) (core j t) t) →
      ThroughHorizon q L δ Ccover K H N k (eT ψ).vorticity (μ 1) ∧
      (∀t∈Icc te H,core n t<Scales.d q L n*(ap/64) ∧ ∀i l:Fin 4,i≠l→
        Scales.d q L n*(ap/2)<‖centers (μ 1 n) i t-centers (μ 1 n) l t‖) ∧
      ∀S≥0,te+τ*S≤H→
        OutgoingStageData q L H te S rn ap Rpair Cpair Cgrowth K E N n (eT ψ).vorticity (μ 1) uOut
          (Circle.exp (Φ ta-0)*qSection) ∧
        FullAgeImpulseData H q L δ Tplus Cgeometry K ta sout S N k (eT ψ).vorticity (μ 1) := by
  dsimp only
  intro hStages hInherited hMacroPast hPreBox hPreCore hPreVar hOtherPast hΦ hCross hInitial hPast hDiameter
  let n:=k+1
  let τ:=Scales.tau q L n
  let Aend:=ta+τ*Tplus
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
  have hInitialKeep:=hInitial
  obtain ⟨hConc,hTube,sout,hSo,hRadius,_,hUnique,_,_,_,_,hInitialOut⟩:=hInitial
  have hτ:0<τ:=Scales.tau_pos q L n
  have hsout:0<sout:=(sub_pos.mpr hbTa).trans hSo.1
  have hsT:sout<Tplus:=hSo.2.trans hTaB
  let te:=time ta τ sout
  have hte:0≤te:=add_nonneg hta.le (mul_nonneg hτ.le hsout.le)
  have hteA:te<Aend:=by
    dsimp only [te,Aend,time]
    linarith only [mul_lt_mul_of_pos_left hsT hτ]
  have hCompact:=compact_from_raw_core (hteA.le.trans hArcOne) hta.le ⟨hsout.le,hsT.le⟩ hap.le hapmax
    hCcover hδarc hk.le p (uOut 0) hTag ψ uRef hDiameter
    (fun z hz=>hTube z ⟨hz.1,hz.2.trans hsT.le⟩) hPreBox
    (fun t ht=>(hPast t ⟨ht.1,ht.2.trans hteA.le⟩).1)
  refine ⟨hInitialKeep,sout,hSo,hRadius,hCompact,?_⟩
  intro H hH hH1 hMacro hOther
  let T:=max Aend H
  have hAT:Aend≤T:=le_max_left _ _
  have hHT:H≤T:=le_max_right _ _
  have hT1:T≤1:=max_le hArcOne hH1
  have hAllMacro:∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius
      (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t)))
      (fun _ t=>TransportedCanonicalReference.reference 1 ((eT ψ).vorticity) t+(Scales.R L j:Plane)) t≤δ*Scales.R L j:=by
    intro t ht j hj
    by_cases hAH:Aend≤H
    · exact hMacro t ⟨ht.1,by simpa only [T,max_eq_right hAH] using ht.2⟩ j hj
    · exact hMacroPast t ⟨ht.1,by simpa only [T,max_eq_left (le_of_not_ge hAH)] using ht.2⟩ j hj
  have hAllOther:∀t∈Icc (0:ℝ) T,∀j≤N,j≠n→OriginalStageSeparation.StageBounds q L rn ap j (μ 1 j)
      (SourceSupportRadiusContinuity.rawRadius
        (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ j)
        (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t)))
        (centers (μ 1 j)) t) t:=by
    intro t ht j hj hjn
    by_cases hAH:Aend≤H
    · exact hOther t ⟨ht.1,by simpa only [T,max_eq_right hAH] using ht.2⟩ j hj hjn
    · exact hOtherPast t ⟨ht.1,by simpa only [T,max_eq_left (le_of_not_ge hAH)] using ht.2⟩ j hj hjn
  have hContinue:=OriginalOrdinaryDonorContinuation.on_original_histories hq hδ hδmax hrn hap hapmax hrnmax hC
    hT1 hta hTplus hAT hk hbTa hTaB hK hRp hRap degrees hNumeric uRef uOut qSection eQ p eT
    hQuiet hTag hLower ψ Φ hSmall hStages hInherited hAllMacro hPreBox hPreCore hPreVar hAllOther hΦ hCross
    hInitialKeep hPast
  obtain ⟨_,_,snew,hNewSo,hNewRadius,hFullAll,hOutAll⟩:=hContinue
  have he:snew=sout:=hUnique snew ⟨(sub_pos.mpr hbTa).le.trans hNewSo.1.le,hNewSo.2.le⟩ hNewRadius
  subst snew
  let Sbig:=(T-te)/τ
  have hSbig:0<Sbig:=div_pos (sub_pos.mpr (hteA.trans_le hAT)) hτ
  have hEnd:te+τ*Sbig=T:=by dsimp only [Sbig];rw [mul_div_cancel₀ _ hτ.ne'];ring
  have hBig:=hOutAll T ⟨hAT,le_rfl⟩ Sbig hSbig.le hEnd.le
  have hRtwo:Rpair≤2:=by linarith only [hRap,hapmax]
  refine ⟨Or.inr ⟨T,ta,sout,Sbig,_,rn,ap,Rpair,Cpair,Cgrowth,Tplus,Cgeometry,uOut,
    Circle.exp (Φ ta-0)*qSection,hT1,hta.le,hsout.le,hRtwo,hCg,hCgC,hEnd.le,
    hHT.trans_eq hEnd.symm,(fun _=>hCompact),hBig.1,hBig.2⟩,?_,?_⟩
  · intro t ht
    let σ:=(t-te)/τ
    have hσ:σ∈Icc (0:ℝ) Sbig:=⟨div_nonneg (sub_nonneg.mpr ht.1) hτ.le,
      (div_le_div_iff_of_pos_right hτ).mpr (sub_le_sub_right (ht.2.trans hHT) te)⟩
    have hTime:time te τ σ=t:=by dsimp only [time,σ];rw [mul_div_cancel₀ _ hτ.ne'];ring
    have hg:=OriginalOrdinaryDonorContinuation.outgoing_strict_geometry hT1 hte hEnd.le hK hap hapmax hRp hRap
      hk.le p (uOut 0) hTag ψ uOut (Circle.exp (Φ ta-0)*qSection) hBig.1 σ hσ
    change time te (Scales.tau q L n) σ=t at hTime
    rw [hTime] at hg
    exact hg
  · intro S hS hSEnd
    have hSS:S≤Sbig:=(le_div_iff₀ hτ).mpr (by linarith only [hSEnd,hHT])
    exact outgoing_on_prefix hH hHT hT1 hta.le hsout.le hS hSS (by linarith only [hK])
      (lt_of_lt_of_le (sq_pos_of_pos (Scales.eta_pos q L n)) (le_max_left _ _)) hk.le hSEnd
      p (uOut 0) hTag ψ uOut (Circle.exp (Φ ta-0)*qSection) hBig.1 hBig.2

end EulerLean.Patch.OriginalOrdinaryDonorHistory
