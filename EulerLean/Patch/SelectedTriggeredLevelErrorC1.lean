import EulerLean.Patch.SelectedFinePhaseSameCapC1
import EulerLean.Patch.SelectedQuietPhaseDriftC1
import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Vortex.SourceEntryMatching

/-! Actual triggered level-state estimate.
Printed35--36,59--61: honest stopped prefixes and a literal level equality,
not existence of a crossing or any outgoing/stage conclusion.
Universal Cmatch and fixed small hStar precede every L/N; no uniform
smallness of the displayed clock-dependent error is asserted. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedTriggeredLevelErrorHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

-- Exact existing private value adapter, applied only to internally retained output.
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




theorem triggered_level_error_at : ∃ Cmatch:ℝ,0<Cmatch ∧
    ∀hStar:ℝ,|hStar|≤1/16 →
    ∀ {q L B δ rn ap C Cfr sEnt c ε η Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ tin S:ℝ},
    3≤q → 0<δ → δ≤1/64 → 0<rn → rn≤1/16 → 1≤C →
    ∀ degrees:Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ {N:ℕ} {hq0:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N}
    {u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)},
    QuietData q L B δ rn C N eQ pquiet →
    TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT →
    LowerMatchingData q L B N pquiet u eQ eT →
    SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N pquiet u eQ eT →
    ∀(ψ:ℝ)(n:Fin (N+1)),(n:ℕ)<N → 0≤tin → 0≤S →
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let T:=tin+τ*S
    0<T → T≤1 → tin/τ≤1 →
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    ∀(_hMacro:∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)
      (_hBox:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→axes q L k (μ 1) t∈SourceQuietChartClosure.sourceBox)
      (_hCore:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)
      (_hHighGap:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
        (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)
      (_hHighCore:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))
      (Φ:Fin 2→ℝ→ℝ)
      (_hGiven:GivenCoefficientPairData q L δ 0 (T/τ) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ)
      (_hHalfCore:∀t∈Icc (0:ℝ) T,core n t≤d*(rn/2))
      (_hVariance:∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(Scales.a q L n)^2)
      (_hGap:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase (n:ℕ),∀i j:Fin 4,j≠i→
        c*Scales.d q L k+2*core k t≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖),
    let A:=fun h s=>action q L n (μ h) (time tin τ s)
    let U:=fun h s=>unstable q L n (μ h) (time tin τ s)
    let V:=fun h s=>stable q L n (μ h) (time tin τ s)
    let Δ:=fun s=>U 1 s-U 0 s
    let a:=fun s=>SourceSaddleRateDifference.effectiveRate (A 1 s,U 1 s,V 1 s) (A 0 s,U 0 s,V 0 s)
    ∀(_hEarly:∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)
      (_hLate:∀s∈Icc sEnt S,(cw/2)*Scales.epsilon q L n≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
        CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*Scales.epsilon q L n)
      (_hTerminal:sEnt≤S→Δ S≤hStar),
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ ∧
    GivenCoefficientPairData q L δ 0 (T/τ) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
    ∀ t∈Icc (0:ℝ) T,
      unstable q L n (μ 1) t-unstable q L n (μ 0) t=hStar →
    let p:=actualParameters q L (μ 1) n (Φ 1) t
    let w:=Scales.ReferenceBox.width q L n
    let E:=max (|HierarchySourceActionIntegralC1.actionConstant (2*C)| *
        (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*t)
      (max (|B| *w) (max (|HierarchySourceStableBoundC1.stableConstant (2*C)| *w)
        (|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *
          Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))))
    let y:=fun i=>center (density d 1 (μ 1 n i t))
    let Yc:=fun i=>y i-Vortex.centroid (y 0) (y 1) (y 2) (y 3)
    max (max |p.1.1-1| (max |p.1.2.1-hStar| |p.1.2.2|)) ‖p.2.2‖≤E ∧
      ‖Yc-CenteredGeometry.configuration 1 hStar 0 (Φ 1 t) 0‖≤Cmatch*E := by
  obtain ⟨Cmatch,hCm,hMatch⟩:=SourceEntryMatching.exists_distance_bound
  refine ⟨Cmatch,hCm,?_⟩
  intro hStar hStarBound q L B δ rn ap C Cfr sEnt c ε η Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ tin S
    hq hδ hδmax hrn hrnmax hC degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower hCurCap
    ψ n hn htin hS
  dsimp only
  intro hT hEnd hPre
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  let T:=tin+τ*S
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B pquiet
    else TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).inverseFlow else (eT ψ).inverseFlow
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B pquiet
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
  let Z:=fun h=>TransportedCanonicalReference.reference 1 (Ω h)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hCvar:0≤2*C:=by linarith only [hC]
  have hL:=hNumeric.1
  have hScale:=hNumeric.2.1
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 pquiet
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties pquiet (u 0) hTagT ψ
  have hAll (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h) ∧ MemLp (Ω0 h) 1 volume ∧ MemLp (Ω0 h) ⊤ volume ∧
      Ω0 h=HierarchyVelocitySplitting.density q L N strength (μ0 h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1 ∧
        HasCompactSupport (μ0 h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
          (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ0 h k i=0 ∧ μ h k i=0:=by
    fin_cases h
    · exact hQP
    · exact hTP
  intro hMacroStop hBoxStop hCoreStop hHighGap hHighCore Φ hGiven hHalfCore hVariance hGap hEarly hLate hTerminal
  have hCurrent:=hCurCap ψ n hn tin S htin hS hEnd hPre hMacroStop
    (fun t ht=>hBoxStop t ht n le_rfl) hHalfCore hVariance hGap hEarly hLate hTerminal
  refine ⟨hCurrent,hGiven,?_⟩
  -- Both original histories and their genuine product-ASM are restricted first.
  have hFlow (h:Fin 2):Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h):=
    (hAll h).1.restrict hT.le hEnd
  have hTr (h:Fin 2)(k:ℕ)(i:Fin 4):Flow.ExactTransportOn T (μ h k i) (μ0 h k i) (X h):=
    ((hAll h).2.2.2.2.2.1 k i).restrict hEnd
  have hOmegaTr (h:Fin 2):Flow.ExactTransportOn T (Ω h) (Ω0 h) (X h):=(hAll h).2.1.restrict hEnd
  have hMu (h:Fin 2)(k:ℕ)(hk:k≤N)(i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ h k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict
      ((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.2 hEnd
  have hTime (t:ℝ)(ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hReg (h:Fin 2)(k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1
    (μ h k) (μ0 h k) ((hAll h).2.2.2.2.2.1 k)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hMacro (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(k:ℕ)(hk:k≤N)(i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z h t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQuiet.2.2.2.2.2.2.2.2.2.2 t (hTime t ht) j).2.2.1.le
    · exact hMacroStop t ht k hk
  have hTop (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):MemLp (μ h n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hFlow h) (hTr h n i)
      ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.1 t ht).1
  have hMom:=hCurrent.1
  have hPacket (h:Fin 2):=packet_parameters (hGiven.1 h)
    (fun t ht=>by
      fin_cases h
      · exact interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 t (hTime t ht) n).1
      · exact hBoxStop t ht n le_rfl)
  have hProb (t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport ((hFlow 1).inverse_at t ht)
      (hTr 1 n i t ht) (memLp_one_iff_integrable.mp ((hAll 1).2.2.2.2.2.2.1 n hn.le i).1)
      ((hAll 1).2.2.2.2.2.2.1 n hn.le i).2.2.1
  have hCenters (t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):centers (μ 1 n) i t∈
      Metric.closedBall (Z 1 t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hFlow 1) (hTr 1 n i)
        ((hAll 1).2.2.2.2.2.2.1 n hn.le i).1 t ht).1
      (hTop 1 t ht i) (hProb t ht i).2.1
      ((hProb t ht i).2.2.trans ((hAll 1).2.2.2.2.2.2.1 n hn.le i).2.2.2.1)
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro 1 t ht n hn.le i)).2.2
  have hCoordinates (t:ℝ)(ht:t∈Icc (0:ℝ) T):=SourceQuietChartPaths.coordinates (hBoxStop t ht n le_rfl)
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ 1 n)
  let p:=fun s=>actualParameters q L (μ 1) n (Φ 1) (time 0 τ s)
  have hNativeTime (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):time 0 τ s∈Icc (0:ℝ) T:=by
    constructor
    · simp only [time,zero_add];exact mul_nonneg hτ.le hs.1
    · simp only [time,zero_add];simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2
  have hAt (t:ℝ):time 0 τ (t/τ)=t:=by simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hBounds (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):
      |(p s).1.1-1|≤1/16 ∧ |(p s).1.2.1|≤1/16 ∧ |(p s).1.2.2|≤1/16 ∧ ‖(p s).2.2‖≤1/16:=by
    have hp: (p s).1∈smallSaddleBox := (hPacket 1 _ (hNativeTime s hs)).2.1
    have hxi: ‖(p s).2.2‖≤1/16 := (hPacket 1 _ (hNativeTime s hs)).2.2.1
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,hxi⟩ <;>
      linarith only [hp.1.1,hp.1.2,hp.2.1.1,hp.2.1.2,hp.2.2.1,hp.2.2.2]
  have hChart (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):
      CenteredChart.axesCLM (fun i=>centers ν i s)=FullChartSmooth.inverseTuple (p s):=
    (hPacket 1 _ (hNativeTime s hs)).2.2.2
  have hRadius (t:ℝ)(ht:t∈Icc (0:ℝ) T):∀i,
      ‖centers (μ 1 n) i t-Vortex.centroid (centers (μ 1 n) 0 t) (centers (μ 1 n) 1 t)
        (centers (μ 1 n) 2 t) (centers (μ 1 n) 3 t)‖≤2*d:=by
    have hb:=hBounds (t/τ) ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    dsimp only [p] at hb
    rw [hAt] at hb
    exact (SourceChartPhysicalRadiusC1.bound_at hd (μ 1 n · t) (hTop 1 t ht)
      (fun _=>Z 1 t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hMacro 1 t ht n hn.le)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (hPacket 1 t ht).2.2.2).2
  have hVar (t:ℝ)(ht:t∈Icc (0:ℝ) T):(∑i,variance (μ 1 n i t))≤4*(2*C)*(Scales.a q L n)^2:=by
    simpa only [show 4*(2*C)=8*C by ring] using hVariance t ht
  have hSupp (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ))(i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i s) rn→ν i s x=0:=by
    let t:=time 0 τ s
    have ht:=hNativeTime s hs
    have hPhysical:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ 1 n) i t) (d*(rn/2))→μ 1 n i t x=0:=
      (((hReg 1 n).2.2.2.2.1 t (hTime t ht) _ (mul_nonneg hd.le (half_pos hrn).le)).mp (hHalfCore t ht)) i
    have hc:=(SourceCenteredCarrierScalingC1.properties hd (hTop 1 t ht i) (hMacro 1 t ht n hn.le i)).2.2.2.mp hPhysical
    filter_upwards [hc] with x hx hxOut
    exact hx (fun hin=>hxOut (Metric.closedBall_subset_ball (half_lt_self hrn) hin))
  have hDisk (i:Fin 4):μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i):=by
    change TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ n i=ᵐ[volume] _
    rw [(hLower ψ n hn i).2.1]
    apply Eventually.of_forall
    intro x
    simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn.le,QuietHierarchyEulerParameterFamily.centers]
    rfl
  have hUinit:|pquiet.val n|≤1/16:=by
    have hp:=pquiet.property n
    have hw:=hNumeric.2.2.2.2.2.2.2.2.2.1 n
    exact hp.trans hw.le
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm (Ω0 1) 1 volume).toReal+(eLpNorm (Ω0 1) (ENNReal.ofReal 3) volume).toReal)
    zero_lt_one (by norm_num) (hAll 1).1 (hAll 1).2.1 (hAll 1).2.2.1 (hAll 1).2.2.2.1 le_rfl
  have hInit:Ω0 1=ᵐ[volume]HierarchyVelocitySplitting.density q L N strength (μ0 1):=
    Eventually.of_forall fun x=>congrFun (hAll 1).2.2.2.2.1 x
  have hAction:=HierarchySourceActionIntegralC1.bound hT hEnd hq hL hScale hδ hδmax hCvar hrn hrnmax hn.le
    (hNumeric.2.2.2.2.1 n) (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.2.1) (fun k hk i=>hMu 1 k hk i)
    (Z 1) hRef.1.continuous.continuousOn (hMacro 1) hCenters hRadius hVar
    (Scales.R L n:Plane) (pquiet.val n) 0 0 hDisk hSupp
    (fun s hs=>⟨_,_,_,_,_,(hBounds s hs).1,(hBounds s hs).2.1,(hBounds s hs).2.2.1,(hBounds s hs).2.2.2,hChart s hs⟩)
  have hStable:=HierarchySourceStableBoundC1.bound hT hEnd hq hL hScale hδ hδmax hCvar hrn hrnmax hn.le
    (hNumeric.2.2.2.2.1 n) (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.2.1) (fun k hk i=>hMu 1 k hk i)
    (Z 1) hRef.1.continuous.continuousOn (hMacro 1) hCenters hRadius hVar
    (Scales.R L n:Plane) (pquiet.val n) 0 hUinit hDisk hSupp
    (fun s=>(p s).1.1) (fun s=>(p s).1.2.1) (fun s=>(p s).1.2.2) (fun s=>(p s).2.1) (fun s=>(p s).2.2)
    (fun s hs=>(hBounds s hs).1) (fun s hs=>(hBounds s hs).2.1)
    (fun s hs=>(hBounds s hs).2.2.1) (fun s hs=>(hBounds s hs).2.2.2) hChart
  have hMid:=HierarchySourceMidpointScaleC1.bound hT hEnd hq hL hScale hδ hδmax hCvar hn.le
    (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun i=>((hAll 1).2.2.2.2.2.2.1 n hn.le i).2.2.2.2.1) (hMu 1 n hn.le)
    (Z 1) (hMacro 1) hCenters hRadius hVar (Scales.R L n:Plane) 1 (pquiet.val n) 0 0 hDisk
  intro t ht hLevel
  let pt:=actualParameters q L (μ 1) n (Φ 1) t
  let w:=Scales.ReferenceBox.width q L n
  let E:=max (|HierarchySourceActionIntegralC1.actionConstant (2*C)| *
      (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*t)
    (max (|B| *w) (max (|HierarchySourceStableBoundC1.stableConstant (2*C)| *w)
      (|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *
        Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))))
  have hs:t/τ∈Icc (0:ℝ) (T/τ):=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hActionEq:pt.1.1=SourceActionRotationC0.action d (μ 1 n) t:=by
    have hm:=hMom 1 t ht
    have hhalf (a b:Plane):(d⁻¹ •a-d⁻¹ •b)/(2:Plane)=(2*d)⁻¹ •(a-b):=by
      simp only [Complex.real_smul,div_eq_mul_inv];push_cast;simp only [mul_inv_rev];ring
    change Intrinsic.A ((center (density d 1 (μ 1 n 0 t))-center (density d 1 (μ 1 n 1 t)))/(2:Plane))
      ((center (density d 1 (μ 1 n 2 t))-center (density d 1 (μ 1 n 3 t)))/(2:Plane))=_
    simp_rw [show ∀i,center (density d 1 (μ 1 n i t))=d⁻¹ •center (μ 1 n i t) from fun i=>(hm i).2.2.1]
    exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)
  have hA:|pt.1.1-1|≤|HierarchySourceActionIntegralC1.actionConstant (2*C)| *
      (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*t:=by
    rw [hActionEq]
    exact ((hAction.2.2.2.2 t ht).2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _)
        (add_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le (div_nonneg (sq_nonneg _) hτ.le))) ht.1)
  have hV:|pt.1.2.2|≤|HierarchySourceStableBoundC1.stableConstant (2*C)| *w:=by
    have hv:=hStable.2.2.2.2.2.2.2.1 (t/τ) hs
    dsimp only [p] at hv
    rw [hAt] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (show 0≤w from add_nonneg (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)))
  have hQuietU:|unstable q L n (μ 0) t|≤|B| *w:=by
    have hm:normalizedCenters eQ pquiet t n=(fun i=>center (density d 1 (μ 0 n i t))):=by
      funext i
      rw [(hMom 0 t ht i).2.2.1]
      simp only [normalizedCenters,radii,CorrectedEnergyStatic.center,ite_true,
        QuietHierarchyInitialCarrier.tag,dif_pos hn.le]
    have hh:=hQuiet.2.2.2.2.2.2.2.2.2.1 t (hTime t ht) n
    change |ContinuousUnstableObservable.value (CenteredChart.axesCLM (normalizedCenters eQ pquiet t n)).1|≤_ at hh
    rw [hm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (show 0≤w from add_nonneg (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)))
  have hU:|pt.1.2.1-hStar|≤|B| *w:=by
    have hEq:pt.1.2.1=unstable q L n (μ 1) t := (hCoordinates t ht).1.symm
    rw [hEq]
    have he:unstable q L n (μ 1) t-hStar=unstable q L n (μ 0) t:=by linarith only [hLevel]
    rw [he]
    exact hQuietU
  have hXiEq:pt.2.2=d⁻¹ •HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t:=by
    change midpointOffset (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
      (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t)))=_
    simp_rw [show ∀i,center (density d 1 (μ 1 n i t))=d⁻¹ •center (μ 1 n i t) from fun i=>(hMom 1 t ht i).2.2.1]
    rw [HierarchySourceMidpointDynamicsC1.midpoint_eq_offset]
    simp only [midpointOffset,Complex.real_smul,ClusterCorrectedTransport.centers,
      CorrectedEnergyStatic.center]
    push_cast
    ring
  have hXi:‖pt.2.2‖≤|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *
      Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q):=by
    rw [hXiEq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    have hx:=(hMid t ht).2.1
    have he:d⁻¹ *‖HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t‖=
        ‖HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t‖/d:=by rw [div_eq_mul_inv,mul_comm]
    rw [he]
    exact hx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le)
  have hError:max (max |pt.1.1-1| (max |pt.1.2.1-hStar| |pt.1.2.2|)) ‖pt.2.2‖≤E:=by
    dsimp only [E]
    exact max_le (max_le (hA.trans (le_max_left _ _)) (max_le
      (hU.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (hV.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))))
      (hXi.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
  refine ⟨hError,?_⟩
  have hReconstruct:=OffsetErrors.configuration_reconstruction (fun i=>center (density d 1 (μ 1 n i t)))
  have he: (fun i=>center (density d 1 (μ 1 n i t))-
      Vortex.centroid (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
        (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t))))=
      CenteredGeometry.configuration pt.1.1 pt.1.2.1 pt.1.2.2 (Φ 1 t) pt.2.2:=by
    funext i
    have hi:=congrFun hReconstruct i
    rw [(hPacket 1 t ht).2.2.2] at hi
    change _+CenteredGeometry.configuration pt.1.1 pt.1.2.1 pt.1.2.2 (Φ 1 t) pt.2.2 i=_ at hi
    exact sub_eq_iff_eq_add.mpr (hi.symm.trans (add_comm _ _))
  rw [he]
  exact (hMatch _ _ _ _ _ _ (hPacket 1 t ht).2.1 hStarBound (hPacket 1 t ht).2.2.1).trans
    (mul_le_mul_of_nonneg_left hError hCm.le)

end EulerLean.Patch.SelectedTriggeredLevelErrorHelper
