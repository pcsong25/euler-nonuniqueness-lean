import EulerLean.Patch.ActualCurrentImpulseDipolePaymentC1
import EulerLean.Scales.HierarchyNeutralTailClock
import EulerLean.Patch.OutgoingSharpStagePaymentC1
import EulerLean.Vortex.ThirdContractionTensorStability

/-! # PRIVATE actual outgoing receiver gradient versus its retained tensor model

Source17--19,43--44: compose the genuine sharp density remainder with the
SAME outgoing tensor-model error at its original exterior pole. The entire
parent packet is retained first. The angle is an output-query implication;
there is no angle selection, receiver-entry clock or selected-stage claim.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OutgoingReceiverGradientModelHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SignedMoment
open HierarchyOutgoingPairImpulseRateC1 HierarchyOutgoingPairComplexMomentC1
open HierarchyOutgoingPairTensorMomentHelper HierarchyOutgoingPairReceiverModelHelper
open OutgoingSharpStagePaymentHelper KernelGradient RemoteGradient CanonicalSpatialRescaling
open scoped ENNReal Topology

/-- Transparent conclusions about the SAME actual densities and exterior pole. -/
def ReceiverGradientModelData (T q L δ tin K Cmom Cpair Rpair Cabs E a : ℝ)
    (nPrev : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (qrot : Circle) (X : Plane) : Prop :=
  let n := nPrev+1
  let dR := Scales.d q L nPrev
  let sigma := Scales.d q L n/dR
  let gamma := Scales.Gamma q L n/Scales.Gamma q L nPrev
  let r := Scales.timeRatio q L nPrev
  let sR := r*a
  let vSpeed := gamma/sigma
  let t := time tin (Scales.tau q L n) a
  let nuR := fun i => density dR 1 (μ n i t)
  let bR := dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  let xR := dR⁻¹ • X
  let Z := xR-bR
  let D := ‖Z‖
  let epsilon := gamma^2/D^4
  let omega := ClusterEnergy.vorticity (fun i => gamma*strength i) nuR
  let I := ∫ y : Plane, omega y • y
  let P := antiLinear (-2*Complex.I*star I/(star Z)^3)
  let M := ComplexMomentTensor.tensorMoment omega bR
  ReceiverSharpStageData T q L δ tin K Cmom Cpair Rpair Cabs E a nPrev Ω μ u qrot X ∧
  ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E a u qrot ∧
  ∀ thetaD : ℝ, qrot=Circle.exp thetaD →
    let Qmodel := thirdContraction Z (gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR)
    ‖thirdContraction Z M-Qmodel‖/epsilon ≤
      6*Cmom*(E*(r+sR)+320*(Scales.tau q L nPrev*Scales.h L^Scales.beta q)*(r*sR+sR^2)) ∧
    ‖fderiv ℝ (canonicalVelocity omega) xR-(P+Qmodel)‖/epsilon ≤
      Cabs*(sigma+vSpeed*sR)/D*((r+sR)+r*(Scales.eta q L n)^2)+
      6*Cmom*(E*(r+sR)+320*(Scales.tau q L nPrev*Scales.h L^Scales.beta q)*(r*sR+sR^2))

private theorem receiver_gradient_model_at {T q L δ tin K Cmom Cpair Rpair Cabs E a : ℝ}
    {nPrev : ℕ} {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (u : ℝ → VortexState) (qrot : Circle) (X : Plane)
    (hStage : ReceiverSharpStageData T q L δ tin K Cmom Cpair Rpair Cabs E a nPrev Ω μ u qrot X) :
    ReceiverGradientModelData T q L δ tin K Cmom Cpair Rpair Cabs E a nPrev Ω μ u qrot X := by
  let n := nPrev+1
  let dR := Scales.d q L nPrev
  let sigma := Scales.d q L n/dR
  let gamma := Scales.Gamma q L n/Scales.Gamma q L nPrev
  let r := Scales.timeRatio q L nPrev
  let sR := r*a
  let t := time tin (Scales.tau q L n) a
  let nuR := fun i => density dR 1 (μ n i t)
  let bR := dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  let xR := dR⁻¹ • X
  let Z := xR-bR
  let D := ‖Z‖
  let epsilon := gamma^2/D^4
  let omega := ClusterEnergy.vorticity (fun i => gamma*strength i) nuR
  let I := ∫ y : Plane, omega y • y
  let P := antiLinear (-2*Complex.I*star I/(star Z)^3)
  let M := ComplexMomentTensor.tensorMoment omega bR
  have hModel : ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E a u qrot := hStage.1.1
  have hGamma : 0<gamma := div_pos (Scales.Gamma_pos q L n) (Scales.Gamma_pos q L nPrev)
  have hD : 0<D := hStage.2.2.1
  have hEpsilon : 0<epsilon := div_pos (sq_pos_of_pos hGamma) (pow_pos hD 4)
  refine ⟨hStage,hModel,?_⟩
  intro thetaD hTheta
  let Mt := gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR
  let Q := thirdContraction Z M
  let Qt := thirdContraction Z Mt
  let G := fderiv ℝ (canonicalVelocity omega) xR
  let B := E*(r+sR)+320*(Scales.tau q L nPrev*Scales.h L^Scales.beta q)*(r*sR+sR^2)
  have hMoment : ‖M-Mt‖/gamma^2 ≤ Cmom*B := (hModel.2.2.2.2.2.2.2 thetaD hTheta).2.2.2
  have hContraction := ThirdContractionTensorStabilityHelper.norm_difference_le
    (norm_pos_iff.mp hD) M Mt
  have hContract : ‖Q-Qt‖/epsilon ≤ 6*Cmom*B := calc
    _ ≤ (6*‖M-Mt‖/D^4)/epsilon := div_le_div_of_nonneg_right hContraction hEpsilon.le
    _ = 6*(‖M-Mt‖/gamma^2) := by
      dsimp only [epsilon]
      field_simp
    _ ≤ 6*(Cmom*B) := mul_le_mul_of_nonneg_left hMoment (by norm_num)
    _ = _ := by ring
  refine ⟨hContract,?_⟩
  have hPaid : ‖G-(P+Q)‖/epsilon ≤
      Cabs*(sigma+(gamma/sigma)*sR)/D*((r+sR)+r*(Scales.eta q L n)^2) := hStage.2.2.2.2.2.2
  have hSum : G-(P+Qt)=(G-(P+Q))+(Q-Qt) := by
    simp only [sub_add_eq_sub_sub, sub_add_sub_cancel]
  calc
    ‖G-(P+Qt)‖/epsilon = ‖(G-(P+Q))+(Q-Qt)‖/epsilon := congrArg (fun A => ‖A‖/epsilon) hSum
    _ ≤ (‖G-(P+Q)‖+‖Q-Qt‖)/epsilon :=
      div_le_div_of_nonneg_right (norm_add_le _ _) hEpsilon.le
    _ = ‖G-(P+Q)‖/epsilon+‖Q-Qt‖/epsilon := add_div _ _ _
    _ ≤ _ := add_le_add hPaid hContract

theorem exists_constants {rn ap Cinit : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) (hCinit : 0≤Cinit) :
    ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ δPair>0, δPair≤1 ∧ ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ (K c:ℝ),16≤K→0<c→c≤1/4→∃Cstar≥1,
      let Cmom:=(6*K+10)*Cstar+2*Cpair
      let Cabs:=19200*K^2+2048*Cpair*(5*K+1)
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
      (
      (
      ((GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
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
    (∀σ∈Icc (0:ℝ) S,NormalizedExteriorTensorData T q L δ n Ω μ tin K Cmom E Md σ u qrot)) ∧
    ∀nPrev:ℕ,n=nPrev+1→∀v∈Icc (0:ℝ) S,
      ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E v u qrot
      ) ∧
    ∀nPrev:ℕ,n=nPrev+1→∀v∈Icc (0:ℝ) S,∀Xobs:Plane,
      Xobs∈Metric.closedBall
        (TransportedCanonicalReference.reference T Ω (time tin τ v)+(Scales.R L nPrev:Plane))
        (2*δ*Scales.R L nPrev)→
      ReceiverSharpStageData T q L δ tin K Cmom Cpair Rpair Cabs E v nPrev Ω μ u qrot Xobs) ∧
    ∀nPrev:ℕ,n=nPrev+1→∀v∈Icc (0:ℝ) S,∀Xobs:Plane,
      Xobs∈Metric.closedBall
        (TransportedCanonicalReference.reference T Ω (time tin τ v)+(Scales.R L nPrev:Plane))
        (2*δ*Scales.R L nPrev)→
      ReceiverGradientModelData T q L δ tin K Cmom Cpair Rpair Cabs E v nPrev Ω μ u qrot Xobs :=by
  obtain ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    OutgoingSharpStagePaymentHelper.exists_constants hrn hap hapmax hrnmax hCinit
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
  obtain ⟨P02,B02,P13,B13,hOld⟩:=
    hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax hflow hΩtr hΩ1 hΩTop μ μ₀
      htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep
      tin htin hS hEnd hell02 hell13 hPair02 hPair13 hMargin b₀ hDisk hEntry hEntry24 hEntrySupport
      hEta hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hEv0 hEm0
  refine ⟨P02,B02,P13,B13,hOld,?_⟩
  intro nPrev hn v hv Xobs hXobs
  have hStage := hOld.2 nPrev hn v hv Xobs hXobs
  exact receiver_gradient_model_at u qrot Xobs hStage

end EulerLean.Patch.OutgoingReceiverGradientModelHelper

namespace EulerLean.Patch.OutgoingReceiverGradientModelHelper
open Set MeasureTheory Euler Vortex ConfigurationField SourceNormalizationJetsC1
open KernelGradient RemoteGradient CanonicalSpatialRescaling OutgoingSharpStagePaymentHelper
open TriggeredOutgoingFullAgeImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

private theorem actual_epsilon_le {q L D : ℝ} {k : ℕ} (hL : 0 < L) (hD : 0 < D)
    (hLow : Scales.R L k/2 ≤ D*Scales.d q L k) :
    (Scales.Gamma q L (k+1)/Scales.Gamma q L k)^2/D^4 ≤ 16*Scales.epsilon q L k := by
  have hR := Scales.R_pos L k
  have hd := Scales.d_pos q L k
  have hGap : Scales.R L k ≤ 2*D*Scales.d q L k := by linarith only [hLow]
  have hP := pow_le_pow_left₀ hR.le hGap 4
  calc
    _ = (16*((Scales.tau q L k)^2*(Scales.Gamma q L (k+1))^2))/(2*D*Scales.d q L k)^4 := by
      rw [Scales.tau]
      field_simp [hd.ne',hD.ne',(Scales.Gamma_pos q L k).ne']
      ring
    _ ≤ (16*((Scales.tau q L k)^2*(Scales.Gamma q L (k+1))^2))/(Scales.R L k)^4 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hR 4) hP
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (Scales.HierarchyNeutralTailClock.epsilon_clock_le hL k) (by norm_num)

/-- The actual adjacent donor gradient equals the signed outgoing model
up to the post-quadratic, tensor and full-age dipole errors. The section
rotation fixes one donor angle for all times and observation points. -/
theorem signed_model_on_matched_stage {q L B T δ ta sout S Tplus Cgeometry rn ap Rpair Cpair Cgrow K E a C₀ : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (hnN : k+1 ≤ N) (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*Scales.h L^Scales.beta q < δ)
    (hta : 0 ≤ ta) (hsout : 0 ≤ sout) (hS : 0 < S)
    (hEnd : time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*S ≤ T)
    (hK : 16 ≤ K) (hCg : 1 ≤ Cgrow) (hCp : 0 ≤ Cpair) (hEta : (Scales.eta q L (k+1))^2 ≤ E)
    (hGrowthSmall : Cgrow*(E+HierarchyRemoteClockCapsC1.clockCap q L (k+1)*S) ≤ 1/8)
    (hR : 0 < Rpair) (hRrn : Rpair < 3*rn/4) (hRap : Rpair ≤ ap/64) (hap : ap ≤ 1/2)
    (hMargin : 3*(Scales.d q L (k+1)*rn) ≤ δ*Scales.R L (k+1)) (ha : a < 0) (u : ℝ → VortexState)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (p : Parameters q L B N)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) (rot : Circle) :
    let n := k+1
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Z := TransportedCanonicalReference.reference T Ω
    let te := time ta (Scales.tau q L n) sout
    let dR := Scales.d q L k
    let σ := Scales.sigma q L k
    let γ := Scales.Gamma q L n/Scales.Gamma q L k
    let r := Scales.timeRatio q L k
    let θd := Complex.arg (rot : Plane)
    let Cmom := (6*K+10)*Cgrow+2*Cpair
    let Cabs := 19200*K^2+2048*Cpair*(5*K+1)
    MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K E N n Ω μ u rot →
    FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j i t x=0) →
    ∀ v ∈ Icc (0:ℝ) S, ∀ X ∈ Metric.closedBall (Z (time te (Scales.tau q L n) v)+(Scales.R L k : Plane))
      (2*δ*Scales.R L k),
      let s := r*v
      let t := time te (Scales.tau q L n) v
      let z := dR⁻¹ • X-dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) te t
      let D := ‖z‖
      let ω := ClusterEnergy.vorticity (fun i => γ*strength i) (fun i => density dR 1 (μ n i t))
      let G := fderiv ℝ (canonicalVelocity ω) (dR⁻¹ • X)
      let Q := thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r θd s)
      let rem := Cabs*(σ+(γ/σ)*s)/D*((r+s)+r*(Scales.eta q L n)^2)
      let mom := 6*Cmom*(E*(r+s)+320*(Scales.tau q L k*Scales.h L^Scales.beta q)*(r*s+s^2))
      let age := t/Scales.tau q L k
      let imp := 1024*fullAgeConstant Cgeometry K*Real.exp 64*(Scales.positionRatio q L k)^2*(r*age+age^2)
      ReceiverGradientModelData T q L δ te K Cmom Cpair Rpair Cabs E v k Ω μ u rot X ∧
      0 < D ∧ γ^2/D^4 ≤ 16*Scales.epsilon q L k ∧
      ‖G-Q‖/(γ^2/D^4) ≤ rem+mom+imp ∧ ‖G-Q‖/Scales.epsilon q L k ≤ 16*(rem+mom+imp) := by
  dsimp only
  intro hStage hFull hMacro v hv X hX
  let n := k+1
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let te := time ta (Scales.tau q L n) sout
  let t := time te (Scales.tau q L n) v
  let dR := Scales.d q L k
  let γ := Scales.Gamma q L n/Scales.Gamma q L k
  let r := Scales.timeRatio q L k
  let θd := Complex.arg (rot : Plane)
  let z := dR⁻¹ • X-dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) te t
  let D := ‖z‖
  let ε := γ^2/D^4
  let ω := ClusterEnergy.vorticity (fun i => γ*strength i) (fun i => density dR 1 (μ n i t))
  let G := fderiv ℝ (canonicalVelocity ω) (dR⁻¹ • X)
  let P := antiLinear (-2*Complex.I*star (∫ y : Plane, ω y • y)/(star z)^3)
  let Q := thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r θd (r*v))
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (Scales.tau_pos q L n).le hsout)
  have hSharp := sharp_on_matched_stage hnN hT hT1 hq hL hScale hδ hδmax hSmall hte hEnd
    hK hCg hCp hEta hGrowthSmall hR hRrn hRap hap hMargin ha u hSource p he ψ rot hStage hMacro v hv X hX
  have hModel := receiver_gradient_model_at u rot X hSharp
  have hRest := (hModel.2.2 θd (Circle.exp_arg rot).symm).2
  obtain ⟨_,_,hDip⟩ := ActualCurrentImpulseDipolePaymentHelper.current_dipole_at hT hT1 hq hL hScale
    hδ hδmax hSmall hta hS hnN p (u 0) he ψ sout hsout hEnd hFull hMacro
  obtain ⟨_,_,_,_,_,hD,hLow,_,hε,hP⟩ := hDip v hv X hX
  change 0 < ε at hε
  have hεF := Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hL) q k
  have hcmp := actual_epsilon_le (q:=q) (Scales.L_pos_of_log_eight_le hL) hD hLow
  have htri : ‖G-Q‖/ε ≤ ‖G-(P+Q)‖/ε+‖P‖/ε := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hε.le
    have hSum : G-Q=(G-(P+Q))+P := by rw [add_comm P Q,sub_add_eq_sub_sub,sub_add_cancel]
    exact (congrArg norm hSum).le.trans (norm_add_le _ _)
  have hTotal := htri.trans (add_le_add hRest hP)
  refine ⟨hModel,hD,hcmp,hTotal,?_⟩
  change ‖G-Q‖/Scales.epsilon q L k ≤ _
  have hfactor : ε/Scales.epsilon q L k ≤ 16 := (div_le_iff₀ hεF).mpr hcmp
  calc
    _ = (ε/Scales.epsilon q L k)*(‖G-Q‖/ε) := by field_simp [hε.ne',hεF.ne']
    _ ≤ _ := mul_le_mul hfactor hTotal (div_nonneg (norm_nonneg _) hε.le) (by norm_num)

end EulerLean.Patch.OutgoingReceiverGradientModelHelper
