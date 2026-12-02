import EulerLean.Patch.OriginalTopTestedEndpoint
import EulerLean.Patch.VariableCoreActiveGaps
import EulerLean.Patch.OriginalStageSeparation
import EulerLean.Scales.MixedTopOutgoingParameters

/-! Actual top comparison on mixed lower stages. The physical top pair
margin remains ap; only the generic nonself support gap is ap/4.
The literal unfixed grouped factory is shared with the low K chooser. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMixedTopOutgoing
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 HierarchyOutgoingPairImpulseGrowthC1
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredHierarchyTopImprovementOnPrefixC1 (StrictData)
open TriggeredOutgoingFullAgeImpulseHelper TriggeredFixedArcEntryImpulseHelper
open MatchedTriggeredOutgoingImpulse
open Scales
open scoped ENNReal Topology

private def GroupedFactory (rn ap Rpair δPair ηPair Cpair : ℝ) : Prop :=
    ∀ (K c:ℝ),16≤K→0<c→c≤1/4→∃Cstar≥1,
      ∀ {T q L δ s ellCenter ell02 ell13 S:ℝ} {n N:ℕ}
    (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64) (_hSmall:136*Scales.h L^Scales.beta q<δ)
    (_hmargin:3*(Scales.d q L n*rn)+s<ellCenter)
    (_hnN:n≤N) (_hrmax:3*(Scales.d q L n*rn)≤δ*Scales.R L n)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (_hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (_hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (_hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (_hPoint:∀t∈Ioo (0:ℝ) T,
      c*Scales.d q L n≤‖centroid (μ n 0) t-centroid (μ n 2) t‖ ∧
      c*Scales.d q L n≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hPatch02:∀t∈Ioo (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hPatch13:∀t∈Ioo (0:ℝ) T,∀i∈({1,3}:Finset (Fin 4)),∀j∈({0,2}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (_hlocal:∀t∈Icc (0:ℝ) T,∀j:Fin 4,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) t) s→μ n j t y=0)
    (_hsep:∀t∈Icc (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ellCenter≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (tin:ℝ) (_htin:0≤tin) (_hS:0<S) (_hEnd:tin+Scales.tau q L n*S≤T)
    (_hell02:0<ell02) (_hell13:0<ell13)
    (_hPair02:∀t∈Icc (0:ℝ) T,ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖)
    (_hPair13:∀t∈Icc (0:ℝ) T,ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (b₀:Fin 4→Plane)
    (_hDisk:∀i,μ₀ n i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L n) (x-b₀ i))
    (_hEntry:∀i:Fin 4,variance (μ n i tin)+(Scales.d q L n)^2*
      deficit (Scales.a q L n) (μ n i tin)≤(2:ℝ)*(Scales.a q L n)^2)
    (_hEntry24:∀i:Fin 4,(∫x:Plane,μ n i tin x*‖x-centroid (μ n i) tin‖^24)≤
      (2:ℝ)*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hEntrySupport:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) tin)
        (Scales.d q L n*((2:ℝ)*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n)))→
      μ n i tin x=0)
    (_hEta:Scales.eta q L n<ηPair)
    (_hCost:Scales.OutgoingPairConcentrationCostSmall.cost q L ap c K≤δPair)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    (E:ℝ) (_hEtaE:(Scales.eta q L n)^2≤E) (_hEmax:E≤1)
    (_hGrowthSmall:Cstar*(E+HierarchyRemoteClockCapsC1.clockCap q L n*S)≤1/8),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    Ev 0≤E→Em 0≤E→
    ∃(P02potential:ℝ×Plane→ℝ) (B02:Set Plane) (P13potential:ℝ×Plane→ℝ) (B13:Set Plane),
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.firstPairEquiv i)) un P02potential B02 ∧
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.secondPairEquiv i)) un P13potential B13 ∧
      HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S (tin/τ) (μ n) ν ∧
    0<Md ∧ Md*S≤1 ∧
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ n i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    (∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(E+Md*s) ∧ Em s≤Cstar*(E*(1+s)+Md*(s+s^2))) ∧
    (∀σ∈Icc (0:ℝ) S,
      ‖GeneralPairs.q (y σ)-GeneralPairs.q (z σ)‖≤Cstar*(E+Md*S)*(K+σ) ∧
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      3*(K+σ)/8≤‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖) ∧
    (∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,
      time tin τ σ∈Ioo (0:ℝ) T→HierarchyOutgoingPairImpulseRateC1.ImpulseRateData q L N nPrev μ tin K σ) ∧
    (∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,StageGrowthData q L nPrev μ tin K σ) ∧
    ∀σ∈Icc (0:ℝ) S,HierarchyOutgoingPairGroupedCostC1.GroupedCostData q L n μ tin K σ

private theorem from_grouped {rn ap Rpair δPair ηPair Cpair:ℝ}
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (hR:0<Rpair) (hRrn:Rpair<3*rn/4) (hRap:Rpair≤(ap/2)/32)
    (_hδP:0<δPair) (_hδP1:δPair≤1) (_hηP:0<ηPair) (hηP1:ηPair<1)
    (_hηPR:ηPair<Rpair) (_hCpair:1≤Cpair)
    (hFactory:GroupedFactory rn ap Rpair δPair ηPair Cpair) :
      ∀K:ℝ,16≤K→∃Cstar≥1,
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      Scales.eta q L N<ηPair→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K≤δPair→
      Cstar*((Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)≤1/8→
      (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L N/Scales.R L N)+
        (25/8:ℝ)*((Scales.d q L N/Scales.tau q L N)/Scales.R L N)≤δ/2)→
      a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀p:Parameters q L B N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane))
      let _axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        OriginalStageSeparation.StageBounds q L rn ap k (μ k) (core k t) t)→
      (∀t∈Icc (0:ℝ) T,
        let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L N) 1 (μ N i t))
        core N t≤Scales.d q L N*Rpair ∧
        ap≤‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖≤2 ∧
        ap≤‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖≤2 ∧
        (K+t/Scales.tau q L N)/4≤‖GeneralPairs.q y‖)→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω:=by
  intro K hK
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K (ap/4) hK (by positivity : 0<ap/4) (by linarith only [hapmax])
  refine ⟨Cstar,hCstar,?_⟩
  intro q L B δ a N hq0 hq hL hScale hδ hδmax hSmall hEta hCost hGrowthSmall0 hMacroSmall
    ha u hu hA hV hU hC hR0 hDir p e he ψ T hT hT1
  dsimp only
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  let Rn:=Scales.R L N
  let S:=T/τ
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z:=TransportedCanonicalReference.reference 1 Ω
  let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
  let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
    (fun _ t=>Z t+(Scales.R L k:Plane))
  let _axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
    (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
  have hd:0<d:=Scales.d_pos q L N
  have hτ:0<τ:=Scales.tau_pos q L N
  have hRn:0<Rn:=Scales.R_pos L N
  have hS:0<S:=div_pos hT hτ
  have hEnd:0+τ*S=T:=by dsimp only [S];field_simp;ring
  have hτS:τ*S=T:=by simpa only [zero_add] using hEnd
  have hrn32:rn≤1/32:=by linarith only [hrnmax,hapmax]
  have hRone:Rpair≤1:=by linarith only [hRrn,hrnmax,hapmax]
  have hRap8:Rpair≤ap/8:=by linarith only [hRap,hap]
  intro hMacro hLowerStop hTopStop
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPart,htr,hTag,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hTime {t:ℝ} (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
  have hReg (k:ℕ) (hk:k≤N):
      (∀t∈Icc (0:ℝ) 1,∀R≥0,core k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ k j t)) R→μ k j t x=0) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,macroRadius k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) R→μ k j t x=0) ∧
      ∀t∈Icc (0:ℝ) 1,∀j,
        Integrable (fun x:Plane=>μ k j t x •x) volume ∧
        Integrable (fun y:Plane=>CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t) y •y) volume ∧
        center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t))=
          (Scales.d q L k)⁻¹ •center (μ k j t):=by
    have hh:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
      hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
      (fun j=>(hTag k hk j).1) (fun j=>(hTag k hk j).2.1)
      (fun j=>(hTag k hk j).2.2.1) (fun j=>(hTag k hk j).2.2.2.1)
      (fun j=>(hTag k hk j).2.2.2.2.1) (fun j=>(hTag k hk j).2.2.2.2.2) (Scales.R L k:Plane)
    dsimp only at hh
    obtain ⟨_,_,_,_,hCI,hMI,_,_,hMom,_,_,_,_,_⟩:=hh
    exact ⟨hCI,hMI,hMom⟩
  have hCarrier (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):
      ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k j t x=0:=
    ((hReg k hk).2.1 t (hTime ht) _ (mul_pos hδ (Scales.R_pos L k)).le).mp (hMacro t ht k hk)
  have hNowTop (k:ℕ) (hk:k≤N) (j:Fin 4) (t:ℝ) (ht:t∈Icc (0:ℝ) T):MemLp (μ k j t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k j) (hTag k hk j).2.1 t (hTime ht)).1
  have hLowerGap (k:ℕ) (hk:k<N) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),μ k i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ k j t y≠0→(ap/4)*Scales.d q L k≤‖x-y‖:=by
    rcases hLowerStop t ht k hk with hSmall|hRaw
    · have hCore := ((hReg k hk.le).1 t (hTime ht) _
        (mul_nonneg (Scales.d_pos q L k).le hrn.le)).mp hSmall.2
      have hNormal (j:Fin 4) : ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball
          (center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t))) (2*rn)→
            CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t) x=0 := by
        have hh := SourceCenteredCarrierScalingC1.properties (r:=rn) (Scales.d_pos q L k)
          (hNowTop k hk.le j t ht) (hCarrier t ht k hk.le j)
        exact (hh.2.2.2.mp (hCore j)).mono fun x hx ho=>
          hx (fun hin=>ho (Metric.closedBall_subset_ball (by linarith only [hrn] : rn<2*rn) hin))
      obtain ⟨_,_,hA,hU,hV,hξ,θ,hChart⟩ := SourceQuietChartPaths.coordinates hSmall.1
      have hh := SourceChartPhysicalPairGapC1.properties (Scales.d_pos q L k) (fun j=>μ k j t)
        (fun j=>hNowTop k hk.le j t ht) (fun _=>Z t+(Scales.R L k:Plane))
        (fun _=>δ*Scales.R L k) (hCarrier t ht k hk.le) hA hU hV hξ hChart hNormal
      have hCoef:ap/4≤1/2-2*(2*rn) := by linarith only [hrnmax,hapmax]
      have hBound := mul_le_mul_of_nonneg_right hCoef (Scales.d_pos q L k).le
      exact (hh.2.2.2 i).mono fun x hx hn j hj=>(hx hn j hj).mono fun y hy hm=>hBound.trans (hy hm)
    ·
      have hCore := ((hReg k hk.le).1 t (hTime ht) _
        (mul_nonneg (Scales.d_pos q L k).le (by positivity : 0≤ap/64))).mp
        hRaw.2
      have hLocal := VariableCoreActiveGaps.properties (I:=({k}:Set ℕ)) (half_pos hap)
        (fun j=>Scales.d q L j) (fun _=>ap/2)
        (fun j _=>Scales.d_pos q L j) (fun _ _=>le_rfl) (fun _ _=>by linarith only [hapmax])
        (fun j l=>center (μ j l t)) (fun j l=>μ j l t)
        (by
          intro j hj l m hm
          have hjk:j=k:=Set.mem_singleton_iff.mp hj
          subst j
          exact hRaw.1 l m (Finset.ne_of_mem_erase hm))
        (by
          intro j hj l
          have hjk:j=k:=Set.mem_singleton_iff.mp hj
          subst j
          simpa only [show (ap/2)*Scales.d q L k/32=Scales.d q L k*(ap/64) by ring] using hCore l)
      simpa only [show (ap/2)/2=ap/4 by ring] using hLocal.1 k (Set.mem_singleton k) i
  have hTopData (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      (∀i,Integrable (fun x:Plane=>μ N i t x •x) volume) ∧
      (∀i j:Fin 4,i≠j→ap*d≤‖centroid (μ N i) t-centroid (μ N j) t‖) ∧
      (∀i:Fin 4,∀j∈Finset.univ.erase i,∀ᵐx∂(volume:Measure Plane),
        μ N j t x≠0→ap*d/2≤‖centroid (μ N i) t-x‖) ∧
      ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),μ N i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ N j t y≠0→ap*d/2≤‖x-y‖:=by
    let D:=(K+t/τ)/4
    let y:=fun j=>center (CanonicalSpatialRescaling.density d 1 (μ N j t))
    have hD:4≤D:=by have hh:=div_nonneg ht.1 hτ.le;dsimp only [D];linarith only [hK,hh]
    have hCore:=((hReg N le_rfl).1 t (hTime ht) _ (mul_pos hd hR).le).mp (hTopStop t ht).1
    have hID:(fun j:Fin 4=>d⁻¹ •(centroid (μ N j) t-(0:Plane)))=y:=by
      funext j
      simpa only [d,y,sub_zero,TransportMoment.centroid,CorrectedEnergyStatic.center] using
        ((hReg N le_rfl).2.2 t (hTime ht) j).2.2.symm
    exact SourceOutgoingQueryGapsC1.at_time hd hD hap hapmax hR.le hRap8 hflow (μ N) (μ0 N)
      (htr N) (fun j=>(hTag N le_rfl j).2.1) t (hTime ht) 0 hCore (by
        dsimp only
        rw [hID]
        exact ⟨(hTopStop t ht).2.2.2.2.2,(hTopStop t ht).2.1,(hTopStop t ht).2.2.1,
          (hTopStop t ht).2.2.2.1,(hTopStop t ht).2.2.2.2.1⟩)
  have hSame (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (k:ℕ) (hk:k∈(Finset.range (N+1)).erase N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),μ k i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ k j t y≠0→(ap/4)*Scales.d q L k≤‖x-y‖:=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
    exact hLowerGap k (lt_of_le_of_ne hkN (Finset.ne_of_mem_erase hk)) t (Ioo_subset_Icc_self ht) i
  have hRef:=TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hflow hΩtr hΩ1 hΩTop
  have hFlowT:=hflow.restrict hT.le hT1
  have hTrT (k:ℕ) (i:Fin 4):Flow.ExactTransportOn T (μ k i) (μ0 k i) (e ψ).flow:=(htr k i).restrict hT1
  have hμT (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hTag k hk i).2.2.2.2.2 hT1
  have hCarrierT (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0:=by
    rw [hRef t ht]
    exact hCarrier t ht k hk i
  have hcRef:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix hT hT1
    hflow hΩtr hΩ1 hΩTop (Scales.Gamma q L N) (μ N) (μ0 N)
    (htr N) (fun i=>(hTag N le_rfl i).1) (fun i=>(hTag N le_rfl i).2.1)
    (fun i=>(hTag N le_rfl i).2.2.2.2.1) (fun i=>(hTag N le_rfl i).2.2.2.2.2)
    (tout:=0) ⟨le_rfl,hT.le⟩
  have hPoint (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      (ap/4)*d≤‖centroid (μ N 0) t-centroid (μ N 2) t‖ ∧
      (ap/4)*d≤‖centroid (μ N 1) t-centroid (μ N 3) t‖:=by
    have hh:=(hTopData t (Ioo_subset_Icc_self ht)).2.1
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hap] : ap/4≤ap) hd.le).trans (hh 0 2 (by decide))
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hap] : ap/4≤ap) hd.le).trans (hh 1 3 (by decide))
  have hPatch (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i j:Fin 4) (hij:i≠j):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/4)*d≤‖centroid (μ N i) t-x‖:=by
    have hh := (hTopData t (Ioo_subset_Icc_self ht)).2.2.1 i j
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
    exact hh.mono fun x hx hn=>
      (mul_le_mul_of_nonneg_right (by linarith only [hap] : ap/4≤ap/2) hd.le).trans
        (by simpa only [div_mul_eq_mul_div] using hx hn)
  have hDisjoint:Disjoint ({0,2}:Finset (Fin 4)) {1,3}:=by decide
  have hPatch02 (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4) (hi:i∈({0,2}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({1,3}:Finset (Fin 4))):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/4)*d≤‖centroid (μ N i) t-x‖:=by
    apply hPatch t ht i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hi hj
  have hPatch13 (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4) (hi:i∈({1,3}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({0,2}:Finset (Fin 4))):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/4)*d≤‖centroid (μ N i) t-x‖:=by
    apply hPatch t ht i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hj hi
  have hLocal (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid (μ N i) t) (d*Rpair)→μ N i t x=0:=
    ((hReg N le_rfl).1 t (hTime ht) _ (mul_pos hd hR).le).mp (hTopStop t ht).1
  have hSep (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4) (hi:i∈({0,2}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({1,3}:Finset (Fin 4))):
      ap*d≤‖centroid (μ N i) t-centroid (μ N j) t‖:=by
    apply (hTopData t ht).2.1 i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hi hj
  have hPair02 (t:ℝ) (ht:t∈Icc (0:ℝ) T):ap*d≤‖centroid (μ N 0) t-centroid (μ N 2) t‖:=
    (hTopData t ht).2.1 0 2 (by decide)
  have hPair13 (t:ℝ) (ht:t∈Icc (0:ℝ) T):ap*d≤‖centroid (μ N 1) t-centroid (μ N 3) t‖:=
    (hTopData t ht).2.1 1 3 (by decide)
  have hmargin:3*(d*rn)+d*Rpair<ap*d:=by
    have hh:3*rn+Rpair<ap:=by linarith only [hRrn,hrnmax,hap]
    nlinarith only [mul_lt_mul_of_pos_left hh hd]
  have hScaleBudget:136*Scales.h L^Scales.beta q*Rn+((25/8:ℝ)*K+2)*d+
      (25/8:ℝ)*(d/τ)≤δ*Rn/2:=by
    have hh:=mul_le_mul_of_nonneg_right hMacroSmall hRn.le
    change (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(d/Rn)+
      (25/8:ℝ)*((d/τ)/Rn))*Rn≤δ/2*Rn at hh
    have he:(136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(d/Rn)+
        (25/8:ℝ)*((d/τ)/Rn))*Rn=
        136*Scales.h L^Scales.beta q*Rn+((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d/τ):=by
      field_simp [hRn.ne',hτ.ne']
    rw [he] at hh
    linarith only [hh]
  have hPower:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hMacroMargin:2*d≤δ*Rn:=by
    have hCoeff:2≤(25/8:ℝ)*K+2:=by linarith only [hK]
    have hPos0:0≤136*Scales.h L^Scales.beta q*Rn:=by positivity
    have hPos1:0≤(25/8:ℝ)*(d/τ):=by positivity
    have hδRn:0≤δ*Rn:=(mul_pos hδ hRn).le
    nlinarith only [hScaleBudget,mul_le_mul_of_nonneg_right hCoeff hd.le,hPos0,hPos1,hδRn]
  have hrmax:3*(d*rn)≤δ*Rn:=by
    have hh:3*rn≤2:=by linarith only [hrn32]
    exact (by nlinarith only [mul_le_mul_of_nonneg_left hh hd.le] : 3*(d*rn)≤2*d).trans hMacroMargin
  have hInit:=TriggeredHierarchyInitialConcentrationC1.at_zero p (u 0) he ψ N le_rfl (hEta.trans hηP1).le
  have hDisk (i:Fin 4):μ0 N i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L N)
      (x-TriggeredHierarchyInitialData.centers q L B p (u 0) ψ (⟨N,Nat.lt_succ_self N⟩,i)):=by
    exact Eventually.of_forall fun x=>by
      simp only [μ0,TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos (le_refl N),
        TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,
        TranslatedDiskLp.density,sub_eq_add_neg]
  have hClock:=HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=N)
    (tin:=0) (by norm_num) hS.le hEnd.le hT1
  have hGrowthSmall:Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*S)≤1/8:=
    (mul_le_mul_of_nonneg_left
      (by linarith only [hClock.2.1] : (Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*S≤
        (Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)
      (le_trans zero_le_one hCstar)).trans hGrowthSmall0
  have hEmax:(Scales.eta q L N)^2≤1:=by
    have hSq:0≤(Scales.eta q L N)^2:=sq_nonneg _
    nlinarith only [hGrowthSmall0,hCstar,hSq,hPower]
  have hMatching:=TriggeredHierarchyTopOutgoingMatchingC1.at_zero p u he ψ
  have hEv0:=hMatching.2.2.2.2.2.2.1
  have hEm0:=hMatching.2.2.2.2.2.2.2
  rw [←hcRef 0 ⟨le_rfl,hT.le⟩] at hEm0
  have hResult:=hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin le_rfl hrmax
    hFlowT (hΩtr.restrict hT1) hΩ1 hΩTop μ μ0 (fun k _ i=>hTrT k i) (Eventually.of_forall (congrFun hPart))
    (fun k hk i=>(hTag k hk i).1) (fun k hk i=>(hTag k hk i).2.1)
    (fun k hk i=>(hTag k hk i).2.2.1) (fun k hk i=>(hTag k hk i).2.2.2.1)
    (fun k hk i=>(hTag k hk i).2.2.2.2.1) hμT hCarrierT hPoint hPatch02 hPatch13 hSame hLocal hSep
    0 (by norm_num) hS hEnd.le (mul_pos hap hd) (mul_pos hap hd) hPair02 hPair13 hMacroMargin
    (fun i=>TriggeredHierarchyInitialData.centers q L B p (u 0) ψ (⟨N,Nat.lt_succ_self N⟩,i)) hDisk
    (fun i=>(hInit i).2.2.2.2.2.2.2.1)
    (by intro i;simpa only [μ,TransportMoment.centroid,CorrectedEnergyStatic.center,zero_div,add_zero,mul_one] using (hInit i).2.2.2.2.2.2.2.2.2.2.2.1)
    (by intro i;simpa only [μ,TransportMoment.centroid,CorrectedEnergyStatic.center,zero_div] using (hInit i).2.2.2.2.2.2.2.2.2.2.2.2.2)
    hEta hCost ha u hu hA hV hU hC hR0 hDir (Circle.exp ψ)
    ((Scales.eta q L N)^2) le_rfl hEmax hGrowthSmall hEv0
    (by simpa only [time,mul_zero,add_zero] using hEm0)
  have hComparison:TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ):=hResult
  obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd,hMdS,hMom,hJets,hEvAC,hEmAC,hNonneg,hGrowth,hGeometry,hRate,hStage,hGrouped⟩:=hResult
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ N)
  let y:=fun σ i=>centroid (ν i) σ
  let z:=SourceArcCenteredReference.reference (Circle.exp ψ) u
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L N
  let ε:=Cstar*((Scales.eta q L N)^2+Md*S)
  have hε0:0≤ε:=mul_nonneg (zero_le_one.trans hCstar)
    (add_nonneg (sq_nonneg _) (mul_nonneg hMd.le hS.le))
  have hStageTime (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):time 0 τ σ∈Icc (0:ℝ) T:=
    ⟨by simpa only [time,zero_add] using mul_nonneg hτ.le hs.1,
      by simpa only [hτS,zero_add,time] using mul_le_mul_of_nonneg_left hs.2 hτ.le⟩
  have hPhysical (σ:ℝ) (hs:σ∈Icc (0:ℝ) S) (i:Fin 4):
      ‖centroid (μ N i) (time 0 τ σ)-c_ (time 0 τ σ)‖≤d*((3+ε)*(K+σ)+1):=by
    have hκ:0<K+σ:=by linarith only [hK,hs.1]
    have hRefBounds:=SourceOutgoingReferenceNorms.bounds ha hK (fun t ht=>(hu t ht).2)
      (fun t ht=>(hu t ht).1) hA hV hU hC hR0 (Circle.exp ψ) σ hs.1
    have hRefMean:SourceRigidResidual.mean (z σ)=0:=
      (SourceArcCenteredReference.properties (Circle.exp ψ) (hu σ (ha.trans_le hs.1)).2
        (hu σ (ha.trans_le hs.1)).1).2.1
    have hBound:Cstar*((Scales.eta q L N)^2+Md*σ)≤ε:=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hMd.le)) (zero_le_one.trans hCstar)
    have hMidpoint:‖GeneralPairs.m₁ (y σ)-d⁻¹ •c_ (time 0 τ σ)-GeneralPairs.m₁ (z σ)‖+
        ‖GeneralPairs.m₂ (y σ)-d⁻¹ •c_ (time 0 τ σ)-GeneralPairs.m₂ (z σ)‖≤ε*(K+σ):=by
      calc
        _≤Cstar*((Scales.eta q L N)^2*(1+σ)+Md*(σ+σ^2)):=(hGrowth σ hs).2
        _=(Cstar*((Scales.eta q L N)^2+Md*σ))*(1+σ):=by ring
        _≤ε*(1+σ):=mul_le_mul_of_nonneg_right hBound (by linarith only [hs.1])
        _≤ε*(K+σ):=mul_le_mul_of_nonneg_left (by linarith only [hK]) hε0
    have hGeo:=hGeometry σ hs
    have hExtent:=SourceOutgoingConfigurationExtent.bound hRefMean hRefBounds.2.2.2
      hGeo.2.1.2.le hGeo.2.2.1.2.le hMidpoint i
    have hIdentity:centroid (μ N i) (time 0 τ σ)-c_ (time 0 τ σ)=
        d •(y σ i-d⁻¹ •c_ (time 0 τ σ)):=by
      have hScaleID:y σ i=d⁻¹ •centroid (μ N i) (time 0 τ σ):=(hMom σ hs i).2.2
      simp only [hScaleID,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [hIdentity,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left hExtent hd.le
  have hZzero:TransportedCanonicalReference.reference T Ω 0=0:=
    (TransportedCanonicalReference.bounds (q:=3) hT (by norm_num)
      hFlowT (hΩtr.restrict hT1) hΩ1 hΩTop
      (M:=(eLpNorm (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ) 1 volume).toReal+
        (eLpNorm (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ) (ENNReal.ofReal 3) volume).toReal) le_rfl).2.1
  have hMean0:SourceMeanCenter.center (μ N) 0=(Rn:Plane):=hMatching.2.1.symm.trans hMatching.2.2.1
  have hEntry:‖SourceMeanCenter.center (μ N) 0-(TransportedCanonicalReference.reference T Ω 0+(Rn:Plane))‖≤(0:ℝ):=by
    rw [hMean0,hZzero,zero_add,sub_self,norm_zero]
  have hRemote:=HierarchyExteriorReferenceEntryConfinementC1.bound hT hT1 hq hL hScale hδ hδmax hSmall
    (Nat.le_refl N) ⟨le_rfl,hT.le⟩ hFlowT (hΩtr.restrict hT1) hΩ1 hΩTop μ μ0
    (fun k _ i=>hTrT k i) (Eventually.of_forall (congrFun hPart))
    (fun k hk i=>(hTag k hk i).1) (fun k hk i=>(hTag k hk i).2.1)
    (fun k hk i=>(hTag k hk i).2.2.1) (fun k hk i=>(hTag k hk i).2.2.2.1)
    (fun i=>(hTag N le_rfl i).2.2.2.2.1) (hμT N le_rfl) hCarrierT 0 le_rfl
    (by positivity) hEntry
  have hMacroStage (σ:ℝ) (hs:σ∈Icc (0:ℝ) S) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane)) (3*δ*Rn/4)→μ N i (time 0 τ σ) x=0:=by
    have hTauSigma:τ*σ≤1:=by simpa only [time,zero_add] using (hStageTime σ hs).2.trans hT1
    have hStage:d*σ≤d/τ:=by
      apply (le_div_iff₀ hτ).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hTauSigma hd.le]
    have hεBound:3+ε≤(25/8:ℝ):=by linarith only [hGrowthSmall]
    have hκ0:0≤K+σ:=by linarith only [hK,hs.1]
    have hWidth:(3+ε)*(K+σ)≤(25/8:ℝ)*(K+σ):=mul_le_mul_of_nonneg_right hεBound hκ0
    have hInternal:d*((3+ε)*(K+σ)+1+Rpair)≤((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d/τ):=by
      calc
        _≤d*((25/8:ℝ)*(K+σ)+2):=mul_le_mul_of_nonneg_left (by linarith only [hWidth,hRone]) hd.le
        _=((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d*σ):=by ring
        _≤((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d/τ):=add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hStage (by norm_num : (0:ℝ)≤25/8))
    have hRemoteHere:‖c_ (time 0 τ σ)-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖≤
        136*Scales.h L^Scales.beta q*Rn:=by
      have hh:=(hRemote (time 0 τ σ) (hStageTime σ hs)).1
      have hPos:0≤136*Scales.h L^Scales.beta q*Rn:=by positivity
      have hRate:‖c_ (time 0 τ σ)-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖≤
          (136*Scales.h L^Scales.beta q*Rn)*(τ*σ):=by
        simpa only [zero_add,sub_zero,time] using hh
      exact hRate.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hTauSigma hPos)
    have hCore:=((hBounds σ hs).2 i).2.2.2.2.2.2
    filter_upwards [hCore] with x hx hout
    by_contra hNonzero
    have hxCore:x∈Metric.closedBall (centroid (μ N i) (time 0 τ σ)) (d*(Rpair/2)):=by
      by_contra hn
      exact hNonzero (hx hn)
    have hxDist:‖x-centroid (μ N i) (time 0 τ σ)‖≤d*(Rpair/2):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hxCore
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTri:‖x-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖≤
        ‖x-centroid (μ N i) (time 0 τ σ)‖+
        ‖centroid (μ N i) (time 0 τ σ)-c_ (time 0 τ σ)‖+
        ‖c_ (time 0 τ σ)-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖:=
      (norm_sub_le_norm_sub_add_norm_sub x (c_ (time 0 τ σ)) _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub x (centroid (μ N i) (time 0 τ σ)) _) le_rfl)
    have hHalf:d*(Rpair/2)≤d*Rpair:=mul_le_mul_of_nonneg_left (by linarith only [hR]) hd.le
    have hδRn:0<δ*Rn:=mul_pos hδ hRn
    nlinarith only [hTri,hxDist,hPhysical σ hs i,hRemoteHere,hInternal,hScaleBudget,hHalf,hδRn]
  have hImpulse:=TriggeredHierarchyFiniteTagDataC1.initial_impulse p (u 0) he ψ N le_rfl
  refine ⟨fun t ht=>⟨hRef t ht,hcRef t ht⟩,⟨hImpulse.2.1,hImpulse.2.2⟩,hComparison,?_⟩
  dsimp only [StrictData]
  intro t ht
  let σ:=t/τ
  have hs:σ∈Icc (0:ℝ) S:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hClockT:time 0 τ σ=t:=by dsimp only [time,σ];field_simp;ring
  have hCoreHalf:core N t≤d*(Rpair/2):=((hReg N le_rfl).1 t (hTime ht) _
    (mul_nonneg hd.le (half_pos hR).le)).mpr fun i=>by
      have hh:=((hBounds σ hs).2 i).2.2.2.2.2.2
      change ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ N i (time 0 τ σ)))
        (d*(Rpair/2))→μ N i (time 0 τ σ) x=0 at hh
      simpa only [hClockT] using hh
  have hMacroNow (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
      (Z t+(Rn:Plane)) (3*δ*Rn/4)→μ N i t x=0:=by
    have hh:=hMacroStage σ hs i
    rw [hClockT,hRef t ht] at hh
    exact hh
  have hMacroRadius:macroRadius N t≤3*δ*Rn/4:=((hReg N le_rfl).2.1 t (hTime ht) _
    (by positivity)).mpr hMacroNow
  have hGeo:=hGeometry σ hs
  have hYPhysical:y σ=(fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t))):=by
    funext i
    change center (CanonicalSpatialRescaling.density d 1 (μ N i (time 0 τ σ)))=_
    rw [hClockT]
  have hGeoNative:
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ):=
    ⟨hGeo.2.1,hGeo.2.2.1,hGeo.2.2.2.2.2,hGeo.2.2.2.2.1⟩
  rw [hYPhysical] at hGeoNative
  have hGeoPhysical:
      (ap<‖GeneralPairs.d₁ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖ ∧
        ‖GeneralPairs.d₁ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖<2) ∧
      (ap<‖GeneralPairs.d₂ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖ ∧
        ‖GeneralPairs.d₂ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖<2) ∧
      (K+t/τ)/4<‖GeneralPairs.q (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖ ∧
      ‖GeneralPairs.q (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖<7*(K+t/τ):=
    hGeoNative
  refine ⟨?_,hMacroNow,hCoreHalf.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hR) hd),?_,
    hGeoPhysical.1,hGeoPhysical.2.1,hGeoPhysical.2.2.1,hGeoPhysical.2.2.2⟩
  · intro i
    have hh:=hPhysical σ hs i
    dsimp only [c_] at hh
    rw [hClockT,hcRef t ht] at hh
    exact hh
  · have hδRn:0<δ*Rn:=mul_pos hδ hRn
    nlinarith only [hMacroRadius,hδRn]


private theorem improvement {rn ap:ℝ} (hrn:0<rn) (hap:0<ap)
    (hapmax:ap≤1/2) (hrnmax:rn≤ap/64):
    let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
      (by norm_num : (0:ℝ)≤2)
    let Rpair := f.choose
    let δPair := f.choose_spec.2.2.2.choose
    let ηPair := f.choose_spec.2.2.2.choose_spec.2.2.choose
    let Cpair := f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose
      ∀K:ℝ,16≤K→∃Cstar≥1,
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      Scales.eta q L N<ηPair→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K≤δPair→
      Cstar*((Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)≤1/8→
      (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L N/Scales.R L N)+
        (25/8:ℝ)*((Scales.d q L N/Scales.tau q L N)/Scales.R L N)≤δ/2)→
      a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀p:Parameters q L B N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane))
      let _axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        OriginalStageSeparation.StageBounds q L rn ap k (μ k) (core k t) t)→
      (∀t∈Icc (0:ℝ) T,
        let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L N) 1 (μ N i t))
        core N t≤Scales.d q L N*Rpair ∧
        ap≤‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖≤2 ∧
        ap≤‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖≤2 ∧
        (K+t/Scales.tau q L N)/4≤‖GeneralPairs.q y‖)→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω:=by
  let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
    (by norm_num : (0:ℝ)≤2)
  exact from_grouped hrn hap hapmax hrnmax f.choose_spec.1 f.choose_spec.2.1 f.choose_spec.2.2.1
    f.choose_spec.2.2.2.choose_spec.1 f.choose_spec.2.2.2.choose_spec.2.1
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.1
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.1
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.1
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose_spec.1
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose_spec.2


private theorem zero_entry {q L δ C : ℝ} {k : ℕ} (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) :
    let n := k+1
    let d := d q L n
    let Γ := Gamma q L n
    let ρ := fun i => CanonicalSpatialRescaling.density d 1 (μ n i 0)
    let ω := ClusterVarianceDynamics.clusterVorticity (fun i => Γ*strength i) (μ n)
    let I := TransportMoment.centroid ω
    let ξ := (CenteredChart.axesCLM (fun i => center (ρ i))).2
    (∀ i, Integrable (fun x : Plane => μ n i 0 x • x) volume ∧
      Integrable (fun x : Plane => ρ i x • x) volume ∧ center (ρ i) = d⁻¹ • center (μ n i 0)) →
    Integrable (fun x : Plane => ω 0 x • x) volume → I 0 = 0 → ξ = 0 →
      TriggeredEntryData q L δ 0 C n n μ 0 := by
  dsimp only
  intro hMom hI hZero hξ B hq p v e he ψ hμ k' hIndex Z hCar hCore hChart
  have hkk : k'=k := by omega
  subst k'
  dsimp only
  refine ⟨⟨hI,hZero,?_⟩,?_⟩
  · intro t ht
    have : t=0 := le_antisymm ht.2 ht.1
    subst t
    exact ⟨hMom,by simp only [hZero,hξ,smul_zero],by simp only [hZero,norm_zero,mul_zero,zero_mul,le_refl],
      by simp only [hξ,norm_zero,mul_zero,zero_mul,le_refl]⟩
  · intro s hs
    have : s=0 := le_antisymm hs.2 hs.1
    subst s
    simp only [time,mul_zero,add_zero,hZero,norm_zero,zero_mul,le_refl]

/-- No startup horizon is chosen here: every tested positive physical T
with its already-proved top comparison gives the exact original stage
and full-age impulse. All old comparison outputs are retained FIRST. -/
private theorem from_comparison {q L B δ rn ap Rp Cp Cg K T Cgeometry : ℝ} {k : ℕ} {hq₀ : 1 < q}
    (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hCg : 1 ≤ Cg) (hGrow : Cg*((eta q L (k+1))^2+320*h L^beta q) ≤ 1/8)
    (p : Parameters q L B (k+1)) (u : ℝ → VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) :
    let n := k+1
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let S := T/tau q L n
    TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rp Cp Cg K T n μ Ω u (Circle.exp ψ) →
    TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rp Cp Cg K T n μ Ω u (Circle.exp ψ) ∧
    0<S ∧ Cg*((eta q L n)^2+HierarchyRemoteClockCapsC1.clockCap q L n*S) ≤ 1/8 ∧
    OutgoingStageData q L T 0 S rn ap Rp Cp Cg K ((eta q L n)^2) n n Ω μ u (Circle.exp ψ) ∧
    FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 S n k Ω μ := by
  dsimp only
  intro hComp
  let n := k+1
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω := (e ψ).vorticity
  let τ := tau q L n
  let Γ := Gamma q L n
  let S := T/τ
  let I := TransportMoment.centroid (ClusterVarianceDynamics.clusterVorticity (fun i => Γ*strength i) (μ n))
  have hτ := tau_pos q L n
  have hS : 0 < S := div_pos hT hτ
  have hEnd : 0+τ*S=T := by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne',zero_add]
  obtain ⟨hF,hΩ,h1,hTop,hInit,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hPart : TriggeredHierarchyInitialData.initial q L B p (u 0) ψ =ᵐ[volume]
      HierarchyVelocitySplitting.density q L n strength μ₀ := Eventually.of_forall (congrFun hInit)
  have hNow (j : ℕ) (hj : j ≤ n) (i : Fin 4) :=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hTags j hj i).2.2.2.2.2 hT1
  have hNorm := HierarchySignedImpulseNormalizationC1.at_time zero_lt_one (m:=n) (N:=n) le_rfl
    hF hΩ h1 hTop μ μ₀ (fun j _ i => hTr j i) hPart (fun j hj i => (hTags j hj i).1)
    (fun j hj i => (hTags j hj i).2.1) (fun i => (hTags n le_rfl i).2.2.2.2.1)
    (fun i => (hTags n le_rfl i).2.2.2.2.2) 0 ⟨le_rfl,zero_le_one⟩
  have hInitial := TriggeredHierarchyFiniteTagDataC1.initial_impulse p (u 0) he ψ n le_rfl
  have hZero : I 0 = 0 := hInitial.2.2
  have hξ := hNorm.2.2.2.2.1
  rw [show TransportMoment.centroid _ 0 = (0:Plane) from hZero,smul_zero] at hξ
  have hEntry : TriggeredEntryData q L δ 0 (max 52 (12*Cgeometry^2+4)) n n μ 0 :=
    zero_entry μ hNorm.1 hInitial.2.1 hZero hξ
  have hClock := HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=n)
    (tin:=0) le_rfl hS.le hEnd.le hT1
  have hBudget := (mul_le_mul_of_nonneg_left (add_le_add (le_refl ((eta q L n)^2)) hClock.2.1)
    (zero_le_one.trans hCg)).trans hGrow
  refine ⟨hComp,hS,hBudget,OutgoingStageRestriction.of_top hComp,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRate,hGrowth,_⟩ := hComp
  have hDynamics := HierarchySignedImpulseDynamicsC1.at_index hT (m:=n) (N:=n) le_rfl
    (hF.restrict hT.le hT1) (hΩ.restrict hT1) h1 hTop μ μ₀ (fun j _ i => (hTr j i).restrict hT1)
    hPart (fun j hj i => (hTags j hj i).1) (fun j hj i => (hTags j hj i).2.1)
    (fun i => (hTags n le_rfl i).2.2.2.2.1) (hNow n le_rfl)
  dsimp only [FullAgeImpulseData]
  rw [show time 0 (tau q L (k+1)) 0 = 0 by simp [time]]
  refine ⟨hEntry,fun v hv ht => hRate k rfl v hv ht,⟨hDynamics,fun v hv => hGrowth k rfl v hv⟩,?_⟩
  intro v hv
  let t := τ*v
  let H := 256*h L^beta q*R L k^(nu q-3)
  let C := fullAgeConstant Cgeometry K
  have ht : 0 ≤ t := mul_nonneg hτ.le hv.1
  have ht1 : t ≤ 1 := (mul_le_mul_of_nonneg_left hv.2 hτ.le).trans (by simpa only [zero_add] using hEnd.le.trans hT1)
  have hPow : 0 ≤ h L^beta q := (Real.rpow_pos_of_pos (h_pos L) _).le
  have hPow1 : h L^beta q ≤ 1 := by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos_of_log_eight_le hL).le) (beta_pos hq).le
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256) hPow)
    (Real.rpow_nonneg (R_pos L k).le _)
  have hΓ : 0 ≤ Γ := (Gamma_pos q L n).le
  have hAC : 14*K+12 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h7 : 7 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 7).trans h7
  have hStage := hGrowth k rfl v hv
  change ‖I (0+t)‖ ≤ (‖I 0‖+H*Γ*((14*K+12)*(d q L n)^2*t+7*Γ*t^2))*Real.exp ((64*h L^beta q)*t) at hStage
  rw [hZero,norm_zero,zero_add,zero_add] at hStage
  have hCost : (14*K+12)*(d q L n)^2*t+7*Γ*t^2 ≤ C*((d q L n)^2*t+Γ*t^2) := by
    rw [mul_add]
    simp only [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hAC (mul_nonneg (sq_nonneg _) ht))
      (mul_le_mul_of_nonneg_right h7 (mul_nonneg hΓ (sq_nonneg t)))
  have hExp : Real.exp ((64*h L^beta q)*t) ≤ Real.exp 64 := by
    apply Real.exp_le_exp.mpr
    have hh := (mul_le_mul_of_nonneg_left ht1 hPow).trans (by simpa only [mul_one] using hPow1)
    linarith only [hh]
  have hBound := hStage.trans (mul_le_mul (mul_le_mul_of_nonneg_left hCost (mul_nonneg hH hΓ)) hExp
    (Real.exp_pos _).le (by positivity : 0 ≤ H*Γ*(C*((d q L n)^2*t+Γ*t^2))))
  simpa only [time,zero_add] using hBound.trans_eq (by ring)


private def ImprovementFactory (rn ap Rpair δPair ηPair Cpair : ℝ) : Prop :=
      ∀K:ℝ,16≤K→∃Cstar≥1,
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      Scales.eta q L N<ηPair→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K≤δPair→
      Cstar*((Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)≤1/8→
      (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L N/Scales.R L N)+
        (25/8:ℝ)*((Scales.d q L N/Scales.tau q L N)/Scales.R L N)≤δ/2)→
      a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀p:Parameters q L B N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane))
      let _axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        OriginalStageSeparation.StageBounds q L rn ap k (μ k) (core k t) t)→
      (∀t∈Icc (0:ℝ) T,
        let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L N) 1 (μ N i t))
        core N t≤Scales.d q L N*Rpair ∧
        ap≤‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖≤2 ∧
        ap≤‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖≤2 ∧
        (K+t/Scales.tau q L N)/4≤‖GeneralPairs.q y‖)→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω

private def TestedFactory (rn ap Rpair δPair ηPair Cpair : ℝ) : Prop :=
      ∀K:ℝ,16≤K→∃Cstar≥1,
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      Scales.eta q L N<ηPair→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K≤δPair→
      Cstar*((Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)≤1/8→
      (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L N/Scales.R L N)+
        (25/8:ℝ)*((Scales.d q L N/Scales.tau q L N)/Scales.R L N)≤δ/2)→
      a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀p:Parameters q L B N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane))
      let _axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        OriginalStageSeparation.StageBounds q L rn ap k (μ k) (core k t) t)→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) T,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<T/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L T 0 (T/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ

private theorem continue_at {rn ap Rpair δPair ηPair Cpair:ℝ}
    (hap:0<ap) (hapmax:ap≤1/2) (hR:0<Rpair) (hRap:Rpair≤(ap/2)/32)
    (hηPR:ηPair<Rpair) (hCpair:1≤Cpair)
    (hFactory:ImprovementFactory rn ap Rpair δPair ηPair Cpair) :
    TestedFactory rn ap Rpair δPair ηPair Cpair := by
  intro K hK
  obtain ⟨Cstar,hCstar,hRun⟩:=hFactory K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro q L B δ a N hq0 hq hL hScale hδ hδmax hSmall hEta hCost hGrow hMacroSmall
    ha u hu hA hV hU hC hR0 hDir p e he ψ T hT hT1
  dsimp only
  intro hMacro hLower
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=(e ψ).vorticity
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let core:=SourceSupportRadiusContinuity.rawRadius (μ₀ N) F (ClusterCorrectedTransport.centers (μ N))
  let y:=fun t i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t))
  let f₁:=fun t=>‖GeneralPairs.d₁ (y t)‖
  let f₂:=fun t=>‖GeneralPairs.d₂ (y t)‖
  let g:=fun t=>‖GeneralPairs.q (y t)‖-(K+t/τ)/4
  let Good:Set ℝ:= (fun t=>(core t,f₁ t,f₂ t,g t)) ⁻¹' (Iic (d*Rpair) ×ˢ (Icc ap 2 ×ˢ (Icc ap 2 ×ˢ Ici 0)))
  have hτ:=Scales.tau_pos q L N
  have hRunAt (H:ℝ)(hH:0<H)(hHT:H≤T)(hGood:Icc (0:ℝ) H⊆Good):
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      (∀t∈Icc (0:ℝ) H,
        TransportedCanonicalReference.reference H Ω t=TransportedCanonicalReference.reference 1 Ω t ∧
        CanonicalClusterExteriorReferenceC1.reference H Ω (Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K H N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K H N μ μ₀ Ω:=by
    apply hRun hq hL hScale hδ hδmax hSmall hEta hCost hGrow hMacroSmall
      ha u hu hA hV hU hC hR0 hDir p he ψ H hH (hHT.trans hT1)
    · exact fun t ht=>hMacro t ⟨ht.1,ht.2.trans hHT⟩
    · exact fun t ht=>hLower t ⟨ht.1,ht.2.trans hHT⟩
    · intro t ht
      have hh:=hGood ht
      exact ⟨hh.1,hh.2.1.1,hh.2.1.2,hh.2.2.1.1,hh.2.2.1.2,sub_nonneg.mp hh.2.2.2⟩
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hTags,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L N) hF hΩ h1 hTop
    (μ N) (μ₀ N) (hTr N) (fun i=>(hTags N le_rfl i).1) (fun i=>(hTags N le_rfl i).2.1)
    (fun i=>(hTags N le_rfl i).2.2.1) (fun i=>(hTags N le_rfl i).2.2.2.1)
    (fun i=>(hTags N le_rfl i).2.2.2.2.1) (fun i=>(hTags N le_rfl i).2.2.2.2.2) (Scales.R L N:Plane)
  obtain ⟨_,_,hCoreC,_,hCI,_,_,_,hMom,hY,_,_,_,_⟩:=hReg
  have hCoreCt:ContinuousOn core (Icc (0:ℝ) T):=hCoreC.mono (Icc_subset_Icc_right hT1)
  have hPointC (i:Fin 4):ContinuousOn (fun t=>y t i) (Icc (0:ℝ) T):=
    ((continuous_apply i).comp_continuousOn hY).mono (Icc_subset_Icc_right hT1)
  have hf₁:ContinuousOn f₁ (Icc (0:ℝ) T):=((hPointC 0).sub (hPointC 2)).norm
  have hf₂:ContinuousOn f₂ (Icc (0:ℝ) T):=((hPointC 1).sub (hPointC 3)).norm
  have hg:ContinuousOn g (Icc (0:ℝ) T):=by
    have hqC:ContinuousOn (fun t=>GeneralPairs.q (y t)) (Icc (0:ℝ) T):=
      (((hPointC 0).add (hPointC 2)).div_const 2).sub (((hPointC 1).add (hPointC 3)).div_const 2)
    exact hqC.norm.sub (by fun_prop)
  obtain ⟨t₀,ht₀,_,_,_,_,hStart⟩:=TriggeredHierarchyTopSeparatedPrefixC1.exists_prefix ha hK hap
    (by linarith only [hapmax]) hCpair (hEta.trans hηPR) u (fun t ht=>(hu t ht).2)
    (fun t ht=>(hu t ht).1) hA hV hU hC hR0 p he ψ
  have hInitial:=hStart 0 ⟨le_rfl,ht₀.le⟩
  have hStrict0:core 0<d*Rpair ∧ f₁ 0∈Ioo ap 2 ∧ f₂ 0∈Ioo ap 2 ∧ 0<g 0:=
    ⟨hInitial.2.1,hInitial.2.2.2.1,hInitial.2.2.2.2.1,sub_pos.mpr hInitial.2.2.2.2.2.1⟩
  have hClosed:IsClosed (Good∩Icc (0:ℝ) T):=by
    let F:=fun t=>(core t,f₁ t,f₂ t,g t)
    have hc:ContinuousOn F (Icc (0:ℝ) T):=hCoreCt.prodMk (hf₁.prodMk (hf₂.prodMk hg))
    simpa only [Good,F,inter_comm] using
      hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.prod (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Ici)))
  have hNear (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hs:core t<d*Rpair ∧ f₁ t∈Ioo ap 2 ∧ f₂ t∈Ioo ap 2 ∧ 0<g t):
      Good∈𝓝[Icc (0:ℝ) T] t:=by
    have h0:=(hCoreCt t ht).eventually (gt_mem_nhds hs.1)
    have h1:=(hf₁ t ht).eventually (isOpen_Ioo.mem_nhds hs.2.1)
    have h2:=(hf₂ t ht).eventually (isOpen_Ioo.mem_nhds hs.2.2.1)
    have h3:=(hg t ht).eventually (lt_mem_nhds hs.2.2.2)
    filter_upwards [h0,h1,h2,h3] with s h0 h1 h2 h3
    exact ⟨h0.le,⟨h1.1.le,h1.2.le⟩,⟨h2.1.le,h2.2.le⟩,h3.le⟩
  have hAll:Icc (0:ℝ) T⊆Good:=hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    ⟨hStrict0.1.le,⟨hStrict0.2.1.1.le,hStrict0.2.1.2.le⟩,⟨hStrict0.2.2.1.1.le,hStrict0.2.2.1.2.le⟩,hStrict0.2.2.2.le⟩
    (fun t ht hPast=>by
      have hStrict:core t<d*Rpair ∧ f₁ t∈Ioo ap 2 ∧ f₂ t∈Ioo ap 2 ∧ 0<g t:=by
        by_cases ht0:t=0
        · simpa only [ht0] using hStrict0
        · have hh:=((hRunAt t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2.le hPast).2.2.2) t ⟨ht.1,le_rfl⟩
          exact ⟨hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,sub_pos.mpr hh.2.2.2.2.2.2.1⟩
      have hh:=hNear t (Ico_subset_Icc_self ht) hStrict
      have hi:Ioc t T⊆Icc (0:ℝ) T:=fun s hs=>⟨ht.1.trans hs.1.le,hs.2⟩
      rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
      exact (nhdsWithin_mono t hi) hh)
  obtain ⟨hRefs,hZero,hComparison,hStrict⟩:=hRunAt T hT le_rfl hAll
  have hRawGap (t:ℝ)(ht:t∈Icc (0:ℝ) T)(i j:Fin 4)(hij:i≠j):
      (ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖:=by
    have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
    have hSt:=hStrict t ht
    have hLocal:= (hCI t ht1 (d*Rpair) (mul_nonneg (Scales.d_pos q L N).le hR.le)).mp hSt.2.2.1.le
    have hD:4≤(K+t/τ)/4:=by have hh:=div_nonneg ht.1 hτ.le;linarith only [hK,hh]
    have hID:(fun l:Fin 4=>d⁻¹ •(TransportMoment.centroid (μ N l) t-(0:Plane)))=y t:=by
      funext l
      simpa only [y,d,sub_zero,TransportMoment.centroid,CorrectedEnergyStatic.center,ClusterCorrectedTransport.centers] using (hMom t ht1 l).2.2.symm
    have hG:=SourceOutgoingQueryGapsC1.at_time (Scales.d_pos q L N) hD hap hapmax hR.le
      (by linarith only [hRap,hap] : Rpair≤ap/8) hF (μ N) (μ₀ N) (hTr N)
      (fun l=>(hTags N le_rfl l).2.1) t ht1 0 hLocal (by
        dsimp only
        rw [hID]
        exact ⟨hSt.2.2.2.2.2.2.1.le,hSt.2.2.2.2.1.1.le,hSt.2.2.2.2.1.2.le,
          hSt.2.2.2.2.2.1.1.le,hSt.2.2.2.2.2.1.2.le⟩)
    exact (mul_lt_mul_of_pos_right (half_lt_self hap) (Scales.d_pos q L N)).trans_le (hG.2.1 i j hij)
  refine ⟨hRefs,hZero,hComparison,hStrict,hRawGap,?_⟩
  intro k hk Cgeometry
  subst N
  exact (from_comparison (Cgeometry:=Cgeometry) hT hT1 hq hL hCstar hGrow p u he ψ hComparison).2


/-- The exact literal grouped factory now gives the genuine top stage
on any tested positive prefix with ordinary mixed lower raw geometry.
No lower source chart or assumed top outgoing slab is required. -/
theorem on_tests {rn ap:ℝ} (hrn:0<rn) (hap:0<ap)
    (hapmax:ap≤1/2) (hrnmax:rn≤ap/64) :
    let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
      (by norm_num : (0:ℝ)≤2)
    let Rpair := f.choose
    let δPair := f.choose_spec.2.2.2.choose
    let ηPair := f.choose_spec.2.2.2.choose_spec.2.2.choose
    let Cpair := f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose
      ∀K:ℝ,16≤K→∃Cstar≥1,
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      Scales.eta q L N<ηPair→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K≤δPair→
      Cstar*((Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)≤1/8→
      (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L N/Scales.R L N)+
        (25/8:ℝ)*((Scales.d q L N/Scales.tau q L N)/Scales.R L N)≤δ/2)→
      a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀p:Parameters q L B N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane))
      let _axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        OriginalStageSeparation.StageBounds q L rn ap k (μ k) (core k t) t)→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) T,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<T/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L T 0 (T/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ := by
  let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
    (by norm_num : (0:ℝ)≤2)
  exact continue_at hap hapmax f.choose_spec.1 f.choose_spec.2.2.1
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.1
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose_spec.1
    (improvement hrn hap hapmax hrnmax)

end EulerLean.Patch.OriginalMixedTopOutgoing
