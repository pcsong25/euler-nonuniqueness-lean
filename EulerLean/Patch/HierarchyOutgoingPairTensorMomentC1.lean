import EulerLean.Patch.HierarchyOutgoingPairComplexMomentC1
import EulerLean.Patch.SelectedAdjacentTensorMomentC1
import EulerLean.Patch.SourceProbabilityMoments

/-!
# Original-data outgoing full tensor moment

Printed23,(3.11);43--44,(5.8). ONE outgoing parent and SAME witnesses
retain ALL original conclusions FIRST. Current physical transport and
probability dilation supply genuine normalized tensor rows about the
SAME exterior origin on the entire original closed outgoing stage.
No new factory, phase, threshold, moment/error oracle or clock reset.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairTensorMomentHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SignedMoment
open HierarchyOutgoingPairImpulseRateC1 HierarchyOutgoingPairComplexMomentC1
open scoped ENNReal Topology

/-- Genuine current normalized tensor conclusions, OUTPUT only. -/
def NormalizedExteriorTensorData (T q L δ:ℝ) (n:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (tin K Cmom E Md σ:ℝ) (u:ℝ→VortexState) (qrot:Circle):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let t:=time tin τ σ
  let b:=d⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  let y:=fun i=>center (ν i σ)
  let z:=SourceArcCenteredReference.reference qrot u σ
  let ω:=ClusterEnergy.vorticity strength (fun i=>ν i σ)
  let M:=∫x:Plane,ω x • tensor (x-b) (x-b)
  let P:=tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+
    tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)+
    tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+
    tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b)
  let C:=fun i=>∫x:Plane,ν i σ x • tensor (x-y i) (x-y i)
  let Ev:=‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖
  let Em:=‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖
  (∀i,MemLp (ν i σ) 1 volume ∧ MemLp (ν i σ) ⊤ volume ∧
    (∀ᵐx∂(volume:Measure Plane),0≤ν i σ x) ∧ (∫x:Plane,ν i σ x)=1 ∧
    (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
      (d⁻¹ • (TransportedCanonicalReference.reference T Ω t+(Scales.R L n:Plane)))
      (δ*Scales.R L n/d)→ν i σ x=0)) ∧
  (∀i,Integrable (fun x:Plane=>ν i σ x • x) volume ∧
    Integrable (fun x:Plane=>ν i σ x • tensor (x-b) (x-b)) volume ∧
    Integrable (fun x:Plane=>ν i σ x • tensor (x-y i) (x-y i)) volume ∧
    Integrable (fun x:Plane=>ν i σ x*‖x-y i‖^2) volume ∧ ‖C i‖≤variance (ν i σ)) ∧
  Integrable (fun x:Plane=>ω x • tensor (x-b) (x-b)) volume ∧
  M=P+((C 0-C 2)+(C 1-C 3)) ∧
  ‖M-secondMoment z‖≤(∑i:Fin 4,variance (ν i σ))+4*Em+6*(K+σ)*Ev ∧
  ‖M-secondMoment z‖≤Cmom*(E*(1+σ)+Md*(σ+σ^2))

theorem exists_constants {rn ap Cinit : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) (hCinit : 0≤Cinit) :
    ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ δPair>0, δPair≤1 ∧ ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ (K c:ℝ),16≤K→0<c→c≤1/4→∃Cstar≥1,
      let Cmom:=(6*K+10)*Cstar+2*Cpair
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
      deficit (Scales.a q L n) (μ n i tin)≤Cinit*(Scales.a q L n)^2)
    (_hEntry24:∀i:Fin 4,(∫x:Plane,μ n i tin x*‖x-centroid (μ n i) tin‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hEntrySupport:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) tin)
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n)))→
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
      (GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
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
      time tin τ σ∈Ioo (0:ℝ) T→ImpulseRateData q L N nPrev μ tin K σ) ∧
    ∀σ∈Icc (0:ℝ) S,StaticComplexMomentData q L n μ tin K σ) ∧
    ∀σ∈Icc (0:ℝ) S,NormalizedExteriorTensorData T q L δ n Ω μ tin K Cmom E Md σ u qrot :=by
  obtain ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    HierarchyOutgoingPairComplexMomentC1.exists_constants hrn hap hapmax hrnmax hCinit
  refine ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K c hK hc hcQuarter
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K c hK hc hcQuarter
  refine ⟨Cstar,hCstar,?_⟩
  dsimp only
  intro T q L δ s ellCenter ell02 ell13 S n N hT hT1 hq hL hScale hδ hδmax hSmall
    hmargin hnN hrmax Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin b₀ hDisk hEntry hEntry24 hEntrySupport hEta hCost
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hEv0 hEm0
  obtain ⟨P02,B02,P13,B13,hOut⟩:=
    hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax hflow hΩtr hΩ1 hΩTop μ μ₀
      htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep
      tin htin hS hEnd hell02 hell13 hPair02 hPair13 hMargin b₀ hDisk hEntry hEntry24 hEntrySupport
      hEta hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hEv0 hEm0
  refine ⟨P02,B02,P13,B13,hOut,?_⟩
  intro σ hσ
  dsimp only [NormalizedExteriorTensorData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ σ
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let b:=d⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  have hd:0<d:=Scales.d_pos q L n
  have htC:t∈Icc (0:ℝ) T:=by
    constructor
    · exact add_nonneg htin (mul_nonneg (Scales.tau_pos q L n).le hσ.1)
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 (Scales.tau_pos q L n).le)).trans hEnd
  have hNow1 (i:Fin 4):MemLp (μ n i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (h1 n hnN i) t htC).1
  have hNowTop (i:Fin 4):MemLp (μ n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (hTop n hnN i) t htC).1
  have hProb (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr n hnN i t htC) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)
  have hMass (i:Fin 4):(∫x:Plane,μ n i t x)=1:=(hProb i).2.2.trans (hmass n hnN i)
  have hNorm (i:Fin 4):=SourceProbabilityMoments.probability hd (hNow1 i) (hNowTop i)
    (hProb i).2.1 (hMass i) (hcarrier t htC n hnN i)
  have hBounds:=hOut.2.2.1
  have hMd:=hOut.2.2.2.1
  have hGrowth:=hOut.2.2.2.2.2.2.2.2.2.2.1
  have hGeom:=hOut.2.2.2.2.2.2.2.2.2.2.2.1
  have hTensor:=SelectedAdjacentTensorMomentHelper.adjacent_tensor_at hBounds hσ hK hCstar (zero_le_one.trans hCpair)
    hMd.le hEtaE (fun i=>(hNorm i).2.1) (fun i=>(hNorm i).2.2.1)
    (fun i=>(hNorm i).2.2.2.1) (fun i=>(hNorm i).2.2.2.2) b (1:ℝ) u ha hu
    hA₀ hV₀ hU₀ hC₀ hR₀ qrot (hGeom σ hσ).2.1.2.le (hGeom σ hσ).2.2.1.2.le
    (hGrowth σ hσ).1 (hGrowth σ hσ).2
  refine ⟨hNorm,hTensor.2.1,?_,?_,?_,?_⟩
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.2.2.2.1

end EulerLean.Patch.HierarchyOutgoingPairTensorMomentHelper
