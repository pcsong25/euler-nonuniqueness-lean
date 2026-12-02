import EulerLean.Patch.ActualReceiverCenteredPaths
import EulerLean.Patch.MatchedQuietTriggeredPhysicalFamily
import EulerLean.Patch.QuietReceiverRigidChart

/-! Original-family chart and parameter-jet compatibility.
No selected factory is called: the given original histories are retained.
Generic extraction/closed-path arguments below follow the unchanged private
adapters in LowerCoordinateC1/CommonProjectionsC1; native full jet assembly
is supplied by the public HierarchySourceFullParameterJetC1 producer. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFamilyParameterCompatibilityHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport
open CorrectedEnergyStatic FullChartSmooth SourceOffsetProjection
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

private def nativeParameterRate (q L:ℝ) (N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ) (t:ℝ):FullChartSmooth.Parameters:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z i=>centers ν i z
  let γ:=fun z=>CenteredChart.axesCLM (y z)
  let v:=fun i=>centroidRate (ν i) un u
  let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let Hl:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L j strength μ) u m
  let Hu:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L N j strength μ) u m
  ((fderiv ℝ SourceShapeProjection.shapeMap (γ u)) (CenteredChart.axesCLM v),
    ((((deriv (fun z=>(γ z).1.1) u/(γ u).1.1).im+
      (deriv (fun z=>(γ z).1.2) u/(γ u).1.2).im)/2),
      SourceOffsetProjection.projected (fun i=>y u i-m) Hl+
        SourceOffsetProjection.projected (fun i=>y u i-m) Hu+SourceOffsetProjection.Loff e))

private theorem packet_parameters {q L δ T Cphase Cres:ℝ} {j N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {Φ:ℝ→ℝ}
    (hΦ:PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N Ω μ Φ)
    (hBox:∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))∈SourceQuietChartClosure.sourceBox):
    ∀t∈Icc (0:ℝ) T,
      (∀i,Integrable (fun x:Plane=>μ j i t x • x) volume ∧
        Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ j i t) x • x) volume ∧
        center (density (Scales.d q L j) 1 (μ j i t))=(Scales.d q L j)⁻¹ • center (μ j i t)) ∧
      (actualParameters q L μ j Φ t).1∈smallSaddleBox ∧
      ‖(actualParameters q L μ j Φ t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))=
        FullChartSmooth.inverseTuple (actualParameters q L μ j Φ t):=by
  have hτ:0<Scales.tau q L j:=Scales.tau_pos q L j
  have hEnd:0+Scales.tau q L j*(T/Scales.tau q L j)=T:=by
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hMom:=hΦ.1
  have hInv:=hΦ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro t ht
  have hc:=SourceQuietChartPaths.coordinates (hBox t ht)
  have hU:=hc.1
  have hV:=hc.2.1
  have hA:=hc.2.2.1
  have hUbound:=hc.2.2.2.1
  have hVbound:=hc.2.2.2.2.1
  have hξ:=hc.2.2.2.2.2.1
  have hs:t/Scales.tau q L j∈Icc (-(0/Scales.tau q L j)) (T/Scales.tau q L j):=by
    simpa only [zero_div,neg_zero,mem_Icc] using And.intro (div_nonneg ht.1 hτ.le)
      ((div_le_div_iff_of_pos_right hτ).mpr ht.2)
  have hTime:time 0 (Scales.tau q L j) (t/Scales.tau q L j)=t:=by
    rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  refine ⟨?_,?_,hξ,?_⟩
  · simpa only [hEnd,TransportMoment.centroid,CorrectedEnergyStatic.center] using hMom t (by rwa [hEnd])
  · change ((Intrinsic.A _ _,ActualSaddle.U _ _,ActualSaddle.V _ _)∈smallSaddleBox)
    rw [←hU,←hV]
    simp only [smallSaddleBox,mem_prod,mem_Icc]
    exact ⟨⟨by linarith only [(abs_le.mp hA).1],by linarith only [(abs_le.mp hA).2]⟩,
      ⟨by simpa only [neg_div] using (abs_le.mp hUbound).1,(abs_le.mp hUbound).2⟩,
      ⟨by simpa only [neg_div] using (abs_le.mp hVbound).1,(abs_le.mp hVbound).2⟩⟩
  · simpa only [ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,TransportMoment.centroid,
      CorrectedEnergyStatic.center,hTime,
      actualParameters] using hInv (t/Scales.tau q L j) hs



private theorem parameter_closed
    {q L δ T Cphase Cres:ℝ} {j N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {Φ:ℝ→ℝ}
    (hT:0≤T)
    (hΦ:PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N Ω μ Φ)
    (hBox:∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))∈SourceQuietChartClosure.sourceBox):
    AbsolutelyContinuousOnInterval (actualParameters q L μ j Φ) 0 T ∧
    ContinuousOn (actualParameters q L μ j Φ) (Icc (0:ℝ) T):=by
  let γ:=fun t=>CenteredChart.axesCLM
    (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))
  have hτ:0<Scales.tau q L j:=Scales.tau_pos q L j
  have hEnd:0+Scales.tau q L j*(T/Scales.tau q L j)=T:=by
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hγ:AbsolutelyContinuousOnInterval γ 0 T:=by
    simpa only [γ,hEnd] using hΦ.2.1
  have hPhiAC:AbsolutelyContinuousOnInterval Φ 0 T:=by
    simpa only [hEnd] using hΦ.2.2.2.1
  have hBoxU:∀t∈uIcc (0:ℝ) T,γ t∈SourceQuietChartClosure.sourceBox:=by
    simpa only [uIcc_of_le hT,γ] using hBox
  let A:=fun t=>Intrinsic.A (γ t).1.1 (γ t).1.2
  let U:=fun t=>ContinuousUnstableObservable.value (γ t).1
  let V:=fun t=>CanonicalQuietStopMonitorsC1.stableValue (γ t).1
  let ξ:=fun t=>(γ t).2
  -- This choice is geometric only; it supplies no physical phase path or jet.
  obtain ⟨θ,hChart⟩:=SourceQuietChartPaths.exists_phase γ (uIcc (0:ℝ) T) hBoxU
  have hAUV:=SourceShapePathRegularity.coordinates_ac hγ A U V θ ξ
    (fun t ht=>(hChart t ht).1) (fun t ht=>(hChart t ht).2.1)
    (fun t ht=>(hChart t ht).2.2.1) (fun t ht=>(hChart t ht).2.2.2.2)
  have hU:AbsolutelyContinuousOnInterval (fun t=>ActualSaddle.U (γ t).1.1 (γ t).1.2) 0 T:=
    TransportMoment.absolutelyContinuousOnInterval_congr hAUV.2.1
      (fun t ht=>(SourceQuietChartPaths.coordinates (hBoxU t ht)).1)
  have hV:AbsolutelyContinuousOnInterval (fun t=>ActualSaddle.V (γ t).1.1 (γ t).1.2) 0 T:=
    TransportMoment.absolutelyContinuousOnInterval_congr hAUV.2.2
      (fun t ht=>(SourceQuietChartPaths.coordinates (hBoxU t ht)).2.1)
  have hξ:AbsolutelyContinuousOnInterval ξ 0 T:=
    Euler.absolutelyContinuousOnInterval_comp_lipschitz hγ
      (ContinuousLinearMap.snd ℝ (Plane×Plane) Plane).lipschitz
  have hP:AbsolutelyContinuousOnInterval (actualParameters q L μ j Φ) 0 T:=
    Euler.absolutelyContinuousOnInterval_prodMk
      (Euler.absolutelyContinuousOnInterval_prodMk hAUV.1
        (Euler.absolutelyContinuousOnInterval_prodMk hU hV))
      (Euler.absolutelyContinuousOnInterval_prodMk hPhiAC hξ)
  exact ⟨hP,by simpa only [uIcc_of_le hT] using hP.continuousOn⟩

private theorem pair_closed
    {q L δ T Cphase Cres:ℝ} {j N:ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {Φ:Fin 2→ℝ→ℝ}
    (hT:0≤T)
    (hΦ:∀h,PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ h))
    (hBox:∀h,∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))∈SourceQuietChartClosure.sourceBox):
    let P:=fun h=>actualParameters q L (μ h) j (Φ h)
    (∀h,AbsolutelyContinuousOnInterval (P h) 0 T ∧ ContinuousOn (P h) (Icc (0:ℝ) T)) ∧
    AbsolutelyContinuousOnInterval (fun t=>P 1 t-P 0 t) 0 T ∧
    ContinuousOn (fun t=>P 1 t-P 0 t) (Icc (0:ℝ) T) ∧
    AbsolutelyContinuousOnInterval (fun t=>‖P 1 t-P 0 t‖) 0 T ∧
    ContinuousOn (fun t=>‖P 1 t-P 0 t‖) (Icc (0:ℝ) T):=by
  dsimp only
  have hP:=fun h=>parameter_closed hT (hΦ h) (hBox h)
  have hDiff:AbsolutelyContinuousOnInterval
      (fun t=>actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t) 0 T:=
    (hP 1).1.sub (hP 0).1
  have hNorm:=Euler.absolutelyContinuousOnInterval_comp_lipschitz hDiff
    (lipschitzWith_one_norm : LipschitzWith 1 (norm:Parameters→ℝ))
  exact ⟨hP,hDiff,by simpa only [uIcc_of_le hT] using hDiff.continuousOn,
    hNorm,by simpa only [uIcc_of_le hT] using hNorm.continuousOn⟩


private def LiftJetData (q L δ T Cphase Cres:ℝ) (j N:ℕ)
    (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:ℝ→ℝ):Prop:=
  PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N Ω μ Φ ∧
  ∀t∈Ioo (0:ℝ) T,
    HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 (t/Scales.tau q L j) j N Ω μ ∧
    ∀tinObs τObs sObs:ℝ, time tinObs τObs sObs=t→
      HasDerivAt (fun z=>actualParameters q L μ j Φ (time tinObs τObs z))
        ((τObs/Scales.tau q L j) • nativeParameterRate q L N Ω μ j t) sObs

private theorem lift_packet {q L δ T Cphase Cres:ℝ} {j N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hF:HierarchySourceFullParameterJetC1.FullParameterJetData q L δ 0
      (T/Scales.tau q L j) Cphase Cres j N Ω μ)
    (hAnchor:let a:=CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ j i 0)))
      Complex.arg a.1.1-SourceCommonPhasePaths.relativePhase a.1/2=0):
    ∃Φ:ℝ→ℝ,LiftJetData q L δ T Cphase Cres j N Ω μ Φ:=by
  dsimp only [HierarchySourceFullParameterJetC1.FullParameterJetData] at hF
  obtain ⟨hm,hγ,hγD,Φ,hAC,hC,h0,hD,hPol,hRate,hACn,hCn,h0n,hDn,hPoln,hInv,hRateN,hRes,hJets⟩:=hF
  refine ⟨Φ,?_,?_⟩
  · exact ⟨hm,hγ,hγD,hAC,hC,h0,h0.trans hAnchor,hD,hPol,hRate,
      hACn,hCn,h0n,hDn,hPoln,hInv,hRateN,hRes⟩
  · intro t ht
    have hτ:=Scales.tau_pos q L j
    have hs:t/Scales.tau q L j∈Ioo (-(0/Scales.tau q L j)) (T/Scales.tau q L j):=by
      simpa only [zero_div,neg_zero,mem_Ioo] using
        And.intro (div_pos ht.1 hτ) ((div_lt_div_iff_of_pos_right hτ).mpr ht.2)
    have hTime:time 0 (Scales.tau q L j) (t/Scales.tau q L j)=t:=by
      rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
    have hJ:=hJets (t/Scales.tau q L j) hs
    refine ⟨hJ.1,?_⟩
    intro tinObs τObs sObs he
    have hObs:=hJ.2.2.2 tinObs τObs sObs (he.trans hTime.symm)
    change HasDerivAt
      (fun z=>actualParameters q L μ j Φ
        (time 0 (Scales.tau q L j) ((time tinObs τObs z-0)/Scales.tau q L j)))
      ((τObs/Scales.tau q L j) • nativeParameterRate q L N Ω μ j t) sObs at hObs
    simpa only [sub_zero,time,zero_add,mul_div_cancel₀ _ hτ.ne'] using hObs

private theorem initial_anchor {q L B:ℝ} {N:ℕ} {hq₁:1<q}
    (p:Parameters q L B N) (u:ℝ→VortexState)
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQ:QuietHierarchyEulerParameterFamily.TagData eQ)
    (hLower:LowerMatchingData q L B N p u eQ eT)
    (hWidth:∀m:ℕ,B*Scales.ReferenceBox.width q L m<1/16)
    (ψ:ℝ) (j:Fin (N+1)) (hj:(j:ℕ)<N):
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    ∀h:Fin 2,let a:=CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i 0)))
    Complex.arg a.1.1-SourceCommonPhasePaths.relativePhase a.1/2=0:=by
  dsimp only
  let μQ:=QuietHierarchyInitialCarrier.tag eQ p
  have hAxes:CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μQ j i 0)))=
      FullChartSmooth.inverseTuple ((1,p.val j,0),(0,0)):=by
    simpa only [μQ,QuietHierarchyInitialCarrier.tag,dif_pos hj.le,QuietHierarchyEulerParameterFamily.radii]
      using (QuietHierarchyInitialDataC1.actual_initial_chart hQ hWidth p j).2.1
  have h0:let a:=CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μQ j i 0)))
      Complex.arg a.1.1-SourceCommonPhasePaths.relativePhase a.1/2=0:=by
    dsimp only
    rw [hAxes]
    exact SourceCommonPhaseReconstruction.quiet_anchor (by norm_num)
      ((p.property j).trans (hWidth j).le) (by norm_num)
  intro h
  fin_cases h
  · exact h0
  · have hEq (i:Fin 4):TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ j i 0=
        μQ j i 0:=(hLower ψ j hj i).2.2.1
    change Complex.arg (CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1
      (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ j i 0)))).1.1-
      SourceCommonPhasePaths.relativePhase (CenteredChart.axesCLM (fun i=>center
        (density (Scales.d q L j) 1 (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ j i 0)))).1/2=0
    simpa only [hEq] using h0

private theorem pair_jets {q L δ T Cphase Cres:ℝ} {n N:ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {Φ:Fin (n+1)→Fin 2→ℝ→ℝ}
    (hLift:∀j:Fin (n+1),∀h:Fin 2,LiftJetData q L δ T Cphase Cres j N (Ω h) (μ h) (Φ j h)):
    ActualParameterJetsData q L T n N Ω μ Φ:=by
  intro j t ht
  refine ⟨fun h=>(hLift j h).2 t ht |>.1,?_⟩
  intro tinObs sObs he
  let ratio:=Scales.tau q L n/Scales.tau q L j
  let R:=fun h=>nativeParameterRate q L N (Ω h) (μ h) j t
  let P:=fun h z=>actualParameters q L (μ h) j (Φ j h)
    (time tinObs (Scales.tau q L n) z)
  let dP:=fun z=>P 1 z-P 0 z
  change (∀h,HasDerivAt (P h) (ratio • R h) sObs ∧ deriv (P h) sObs=ratio • R h) ∧
    HasDerivAt dP (ratio • (R 1-R 0)) sObs ∧ deriv dP sObs=ratio • (R 1-R 0) ∧ _
  have hJet (h:Fin 2):HasDerivAt (P h) (ratio • R h) sObs ∧
      deriv (P h) sObs=ratio • R h:=by
    have hh:HasDerivAt (P h) (ratio • R h) sObs:=
      ((hLift j h).2 t ht).2 tinObs (Scales.tau q L n) sObs he
    exact ⟨hh,hh.deriv⟩
  have hPair:HasDerivAt dP (ratio • (R 1-R 0)) sObs:=by
    apply ((hJet 1).1.sub (hJet 0).1).congr_deriv
    exact (smul_sub ratio (R 1) (R 0)).symm
  refine ⟨hJet,hPair,hPair.deriv,?_⟩
  intro ε hε
  have hShift:HasDerivAt (fun h=>dP (sObs+h)) (ratio • (R 1-R 0)) 0:=by
    have hAt:HasDerivAt dP (ratio • (R 1-R 0)) (sObs+id (0:ℝ)):=by
      simpa only [id_eq,add_zero] using hPair
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add sObs)
  have hSlope:=hShift.hasDerivWithinAt.limsup_slope_norm_le
    (s:=Ioi (0:ℝ)) (lt_add_of_pos_right ‖ratio • (R 1-R 0)‖ hε)
  filter_upwards [hSlope,self_mem_nhdsWithin] with h hh hpos
  change 0<h at hpos
  change (‖dP (sObs+h)‖-‖dP sObs‖)/h<‖ratio • (R 1-R 0)‖+ε
  simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos,div_eq_mul_inv,mul_comm] using hh

theorem exists_constants : ∃Cres>0,∃Cphase>0,
    ∀{q L B δ rn CQ:ℝ} {N:ℕ} {hq₁:1<q},
    3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→0<δ→δ≤1/64→
    (∀m:ℕ,B*Scales.ReferenceBox.width q L m<1/16)→
    ∀(p:Parameters q L B N) (u:ℝ→VortexState)
      (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p→
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀ψ:ℝ,∀n:ℕ,n<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀t∈Icc (0:ℝ) T,∀j≤n,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ 1 j i t)))∈SourceQuietChartClosure.sourceBox)→
    ∃Φ:Fin (n+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin (n+1),∀h:Fin 2,PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
      (∀j:Fin (n+1),ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
      ClosedParameterData q L T n μ Φ ∧ ActualParameterJetsData q L T n N Ω μ Φ ∧
      ∀j:Fin (n+1),∀φ:ℝ→ℝ,
        OriginalReceiverStoppedCharts.QuietLift q L j (μ 0) φ→EqOn φ (Φ j 0) (Icc (0:ℝ) T):=by
  obtain ⟨Cres,hCres,Cphase,hCphase,hGiven⟩:=HierarchySourceFullParameterJetC1.exists_bound
  refine ⟨Cres,hCres,Cphase,hCphase,?_⟩
  intro q L B δ rn CQ N hq₁ hq hL hScale hδ hδmax hWidth p u eQ eT hQuiet hTagT hLower ψ n hn T hT hT1
  dsimp only
  intro hBoxT
  let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hQTag:=hQuiet.2.1
  have hPrefix:=hQuiet.2.2.2.2.2.2.2.2.1
  obtain ⟨hFQ,hΩQ,hQ1,hQTop,hQPartition,hTrQ,hPropsQ,_⟩:=
    QuietHierarchyFiniteTagDataC1.properties hQTag hPrefix p
  obtain ⟨hFT,hΩT,hT1',hTTop,hTPartition,hTrT,hPropsT,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hBox (j:Fin (n+1)) (h:Fin 2):∀t∈Icc (0:ℝ) T,
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))∈
        SourceQuietChartClosure.sourceBox:=by
    intro t ht
    fin_cases h
    · exact interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 t ⟨ht.1,ht.2.trans hT1⟩
        ⟨j,(Nat.le_of_lt_succ j.isLt).trans_lt hn |>.trans_le (Nat.le_succ N)⟩).1
    · exact hBoxT t ht j (Nat.le_of_lt_succ j.isLt)
  have hFull (j:Fin (n+1)) (h:Fin 2):HierarchySourceFullParameterJetC1.FullParameterJetData
      q L δ 0 (T/Scales.tau q L j) Cphase Cres j N (Ω h) (μ h):=by
    have hjN:(j:ℕ)≤N:=(Nat.le_of_lt_succ j.isLt).trans hn.le
    have hEnd:0+Scales.tau q L j*(T/Scales.tau q L j)=T:=by
      rw [zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne']
    have hQFull:=@hGiven 1 q L δ (T/Scales.tau q L j) zero_lt_one hq hL hScale hδ hδmax
      j N hjN (div_nonneg hT.le (Scales.tau_pos q L j).le) 0 le_rfl (hEnd.le.trans hT1)
    fin_cases h
    · apply (hQFull hFQ hΩQ hQ1 hQTop _ _ (fun k hk i=>hTrQ k i)
        (Eventually.of_forall (fun x=>congrFun hQPartition x))
        (fun k hk i=>(hPropsQ k hk i).1) (fun k hk i=>(hPropsQ k hk i).2.1)
        (fun k hk i=>(hPropsQ k hk i).2.2.1) (fun k hk i=>(hPropsQ k hk i).2.2.2.1)
        (fun k hk i=>(hPropsQ k hk i).2.2.2.2.1) (fun k hk i=>(hPropsQ k hk i).2.2.2.2.2)).2
      · rwa [hEnd]
      · simpa [hEnd,μ] using hBox j 0
    · apply (hQFull hFT hΩT hT1' hTTop _ _ (fun k hk i=>hTrT k i)
        (Eventually.of_forall (fun x=>congrFun hTPartition x))
        (fun k hk i=>(hPropsT k hk i).1) (fun k hk i=>(hPropsT k hk i).2.1)
        (fun k hk i=>(hPropsT k hk i).2.2.1) (fun k hk i=>(hPropsT k hk i).2.2.2.1)
        (fun k hk i=>(hPropsT k hk i).2.2.2.2.1) (fun k hk i=>(hPropsT k hk i).2.2.2.2.2)).2
      · rwa [hEnd]
      · simpa [hEnd,μ] using hBox j 1
  have hExists (j:Fin (n+1)) (h:Fin 2):∃Φ:ℝ→ℝ,LiftJetData q L δ T Cphase Cres j N (Ω h) (μ h) Φ:=by
    apply lift_packet (hFull j h)
    exact initial_anchor p u hQTag hLower hWidth ψ
      ⟨j,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hn.le)⟩
      ((Nat.le_of_lt_succ j.isLt).trans_lt hn) h
  choose Φ hLift using hExists
  refine ⟨Φ,fun j h=>(hLift j h).1,?_,?_,pair_jets hLift,?_⟩
  · intro j t ht h
    exact packet_parameters (hLift j h).1 (hBox j h) t ht
  · intro j
    exact pair_closed hT.le (fun h=>(hLift j h).1) (hBox j)
  · intro j φ hφ
    exact QuietReceiverRigidChart.eq_on hT.le hT1 (hBox j 0) hφ (hLift j 0).1

end EulerLean.Patch.OriginalFamilyParameterCompatibilityHelper
