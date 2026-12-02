import EulerLean.Patch.HierarchyQuietSelectedTriggeredInitializationC1
import EulerLean.Patch.HierarchySourceCurrentWeightedOtherStopsC1

/-!
# One selected quiet witness and its closed current weighted capability

Printed24,34--35,68--69. Leading phase constants fix the paper allowance
before ONE selected-triggered factory chooses the shared technical witness.
Genuine all-later weighted/core thresholds precede its cofinal chooser LAST.
All original selected families and outputs are retained at the SAME L.
The actual current application uses THAT technical witness internally;
no independent concentration choice, public hard-certificate input,
full-age reset, future crossing or current-stop removal is introduced.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedCurrentWeightedC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SourceSaddleRateDifference MaterialStreamHessian
open HierarchySourceConcentrationC1 HierarchySourceCurrentWeightedDefectC1
open HierarchySourceCurrentWeightedTotalBudgetC1 HierarchySourceCurrentWeightedAllowanceC1
open HierarchySourceCurrentWeightedOtherStopsC1 HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

/-- OUTPUT only: the complete original-history weighted capability at THIS selected C. -/
def CurrentWeightedCapability (q L Cfr hStar sEnt CW cw c δ r C Cr:ℝ):Prop:=
  let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
  let Cvar:=2*C
  let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
  ∀{H tin S:ℝ} (_hH:0<H) (_hH1:H≤1) {n N:ℕ} (_hnN:n≤N)
    (_htin:0≤tin) (_hS:0≤S) (_hEnd:tin+Scales.tau q L n*S≤H)
    (_hPreClock:tin/Scales.tau q L n≤1)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω0:Fin 2→Plane→ℝ) (X Y:Fin 2→ℝ→Plane→Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn H (Ω κ) (Ω0 κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω0 κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω0 κ) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (_htr:∀κ,∀k≤N,∀i,Flow.ExactTransportOn H (μ κ k i) (μ0 κ k i) (X κ))
    (_hInit:∀κ,Ω0 κ=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 κ))
    (_h1:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) 1 volume)
    (_hTop:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 κ k i x)
    (_hmass:∀κ,∀k≤N,∀i,(∫x:Plane,μ0 κ k i x)=1)
    (_hc:∀κ,∀k≤N,∀i,HasCompactSupport (μ0 κ k i))
    (_hμ:∀κ,∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ κ k i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane))),
    let b:=BRef*Scales.ReferenceBox.width q L n
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let Tend:=tin+τ*S
    let s0:=tin/τ
    let Sfull:=Tend/τ
    let Z:=fun κ=>TransportedCanonicalReference.reference H (Ω κ)
    let νfull:=fun κ=>SourceNormalizationExteriorC1.components 0 τ d (μ κ n)
    let νevent:=fun κ=>SourceNormalizationExteriorC1.components tin τ d (μ κ n)
    let Ae:=fun κ s=>action q L n (μ κ) (time tin τ s)
    let Ue:=fun κ s=>unstable q L n (μ κ) (time tin τ s)
    let Ve:=fun κ s=>stable q L n (μ κ) (time tin τ s)
    let Δ:=fun s=>Ue 1 s-Ue 0 s
    let a:=fun s=>effectiveRate (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)
    let Vevent:=fun κ=>ClusterVarianceDynamics.exteriorField strength (νevent κ)
      (velocity tin τ d (fun t=>canonicalVelocity (Ω κ t)))
    let Wfull:=fun s=>(PrescribedExteriorTransport.sourceDefect strength (νfull 1)
      (ClusterVarianceDynamics.exteriorField strength (νfull 1)
        (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))))
      (SourceMeanCenter.center (νfull 1)) (deriv (SourceMeanCenter.center (νfull 1)))
      (fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)) s:ℝ)
    let Jpre:=(1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)
    let Jstable:=∫v in 0..Sfull,|stable q L n (μ 1) (time 0 τ v)|
    let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
    let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
    (∀κ,∀t∈Icc (0:ℝ) Tend,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z κ t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ κ k i t x=0)→
    (∀t∈Ioo (0:ℝ) Tend,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ 1 k l t y≠0→∀i∈Finset.univ.erase l,
        ∀ᵐx∂(volume:Measure Plane),μ 1 k i t x≠0→c*Scales.d q L k≤‖y-x‖)→
    (∀κ,∀t∈Icc (0:ℝ) Tend,axes q L n (μ κ) t∈SourceQuietChartClosure.sourceBox)→
    (∀κ,∀v∈Icc (0:ℝ) Sfull,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centers (νfull κ) i v) r→νfull κ i v x=0)→
    (∀t∈Icc (0:ℝ) Tend,(∑i,variance (μ 1 n i t))≤4*Cvar*(Scales.a q L n)^2)→
    ∀Cinit:Plane,∀Uinit θinit:ℝ,|Uinit|≤1/16→
    (∀i,μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (Cinit+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i))→
    ∀ε:ℝ,0<ε→
    (∀s∈Icc (0:ℝ) S,|Ue 0 s|≤b)→
    (∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)→
    (∀s∈Icc sEnt S,(cw/2)*ε≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*ε)→
    (sEnt≤S→Δ S≤hStar)→
    (((((∀κ,AbsolutelyContinuousOnInterval (Ae κ) 0 S ∧ AbsolutelyContinuousOnInterval (Ue κ) 0 S ∧
      AbsolutelyContinuousOnInterval (Ve κ) 0 S) ∧
    AbsolutelyContinuousOnInterval Δ 0 S ∧ ContinuousOn a (Icc (0:ℝ) S) ∧
    Integrable a ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
    (∀s∈Ioo (0:ℝ) S,HasDerivAt Δ (a s*Δ s+
      Ue 0 s*(coefficientV (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ve 1 s-Ve 0 s)+
        coefficientA (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ae 1 s-Ae 0 s))+
      HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s-
      HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s) s ∧
      |HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s|+
        |HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s|≤
        Cr*((‖offset q L n (μ 1) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 1)) (Vevent 1) s)*
            (∑i,variance (νevent 1 i s)))+
          (‖offset q L n (μ 0) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 0)) (Vevent 0) s)*
            (∑i,variance (νevent 0 i s))))) ∧
    Integrable (fun s=>|Ue 1 s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (S<sEnt→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*S) ∧
    (sEnt≤S→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))) ∧
    (∀σ∈Icc (0:ℝ) S,
      (∫v in 0..s0+σ,|unstable q L n (μ 1) (time 0 τ v)|)=Jpre+(∫s in 0..σ,|Ue 1 s|)) ∧
    (∀Mpre:ℝ,(∀t∈Icc (0:ℝ) tin,|unstable q L n (μ 1) t|≤Mpre)→Jpre≤Mpre*s0) ∧
    (∀s∈Icc (0:ℝ) S,0≤s0+s ∧ s0+s=time tin τ s/τ) ∧
    RawData q L r Cvar Tend n (μ 1) (Ω 1) ∧
    (∀z∈Icc (0:ℝ) Sfull,(∫v in 0..z,Wfull v)≤HierarchySourceDefectBoundC1.shapeConstant*
      (Jpre+b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))+Jstable+Xbudget)+
        256*Scales.h L^Scales.beta q*Tend+Ebudget/τ)) ∧ BudgetData q L r Cvar c tin S sEnt cw CW hStar b n (μ 1) (Ω 1)) ∧
    AllowanceData q L r Cpaper tin S BRef n (μ 1) (Ω 1)) ∧
    (0<Tend→Concentration (Scales.eta q L n) r C Sfull (νfull 1)
      (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))))) ∧
    (0<Tend→ImprovementData q L r C Tend n (μ 1) ∧
      (Cinit=(Scales.R L n:Plane)→∀t∈Icc (0:ℝ) Tend,
        ‖SourceMeanCenter.center (μ 1 n) t-Z 1 t-(Scales.R L n:Plane)‖≤δ*Scales.R L n/4 ∧
        ∀i:Fin 4,(∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z 1 t+(Scales.R L n:Plane))
          (3*δ*Scales.R L n/4)→μ 1 n i t x=0) ∧
          SourceEssentialSupport.essentialSupport (μ 1 n i t)⊆
            Metric.ball (Z 1 t+(Scales.R L n:Plane)) (δ*Scales.R L n)))

theorem exists_constants {q Cfr hStar sEnt CW cw c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar) (hEnt:0≤sEnt) (hCW:0<CW) (hcw:0<cw)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT:=by
  dsimp only
  let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
  let phase:=2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))
  have hFr0:0≤Cfr:=((by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)).trans hCfr
  have hLambda:0<lambda:=lambda_pos
  have hPhase:0≤phase:=by dsimp only [phase];positivity
  have hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda≤Cpaper:=by
    have hh:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPhase : (2:ℝ)≤2+phase) hFr0
    simpa only [Cpaper,HierarchySourceBudgetSmallC1.sourceAllowance,phase,mul_zero,zero_mul,zero_div,add_zero,add_assoc]
      using add_le_add (le_refl (10:ℝ)) hh
  have hPaper0:0<Cpaper:=by
    have he:Cpaper=10+Cfr*(2+phase):=by
      simp only [Cpaper,HierarchySourceBudgetSmallC1.sourceAllowance,phase,add_assoc]
    rw [he]
    positivity
  have hrn32:rn≤1/32:=by linarith only [hrnmax,hapmax]
  have hcsepmax:c≤1/2:=hcmax.trans (by norm_num : (1/4:ℝ)≤1/2)
  obtain ⟨ηQuiet,hηQuiet,hηQuiet1,C,hC,hTechnical,Rpair,hRp,hRrn,hRap,
    δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,Kout,hKout,aOut,haOut,uOut,C₀,hC₀,hSelected,
    Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,hQuiet⟩:=
    HierarchyQuietSelectedTriggeredInitializationC1.exists_constants_with_allowance_and_gap
      hq hCfr hCap hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  let Cvar:=2*C
  let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
  let Cχ:=HierarchySourceMidpointScaleC1.offsetConstant Cvar
  let CA:=HierarchySourceActionIntegralC1.actionConstant Cvar
  let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
  have hCvar:0≤Cvar:=by dsimp only [Cvar];linarith only [hC]
  have hC0:0≤C:=by linarith only [hC]
  have hχ:0≤Cχ:=(sq_nonneg _).trans (le_max_right _ _)
  have hCA:0≤CA:=by dsimp only [CA,HierarchySourceActionIntegralC1.actionConstant];positivity
  have hShape:0<HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
  have hCV:0≤CV:=by dsimp only [CV,HierarchySourceStableBoundC1.stableConstant];positivity
  have hB:0≤BRef:=by
    dsimp only [BRef,HierarchyQuietUnstableFacesC1.referenceConstant,HierarchySourceStableBoundC1.stableConstant]
    positivity
  let K:=1+Cχ+CA
  have hK:0≤K:=by dsimp only [K];positivity
  have hχK:Cχ≤K:=by dsimp only [K];linarith only [hCA]
  have hCAK:CA≤K:=by dsimp only [K];linarith only [hχ]
  obtain ⟨ηcore,hηcore,_,hCoreSmall⟩:=SupportScale.exists_threshold hC0
    (show 0<rn/2 by linarith only [hrn])
  obtain ⟨Cr,hCr,Ccoef,hCcoef,hWeightedAll⟩:=HierarchySourceCurrentWeightedAllowanceC1.exists_threshold
  refine ⟨ηQuiet,hηQuiet,hηQuiet1,C,hC,hTechnical,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,
    ηPair,hηP,hηP1,hηPR,Cpair,hCpair,Kout,hKout,aOut,haOut,uOut,C₀,hC₀,hSelected,
    Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨LW,hLW,hWeighted⟩:=hWeightedAll hq hCfr hStar0 hEnt hCW hcw
    Cvar BRef c hCvar hB hc hcsepmax Lrequest
  obtain ⟨LA,hLA⟩:=eventually_atTop.mp
    (Scales.SourceErrorSmall.eventually_all_small hq hK (show (0:ℝ)<1/32 by norm_num))
  obtain ⟨LV,hLV⟩:=eventually_atTop.mp
    (Scales.ReferenceBox.eventually_all_small hq hCV (show (0:ℝ)<1/32 by norm_num))
  obtain ⟨Lη,hLη,_,hEtaCore⟩:=Scales.SourceEtaSmall.exists_threshold hq hηcore (max LW (max LA LV))
  obtain ⟨L,hLower,hNumerical,hGeneric,hFamilies⟩:=hQuiet (max Lrequest Lη)
  have hηL:Lη≤L:=(le_max_right Lrequest Lη).trans ((le_max_right Ltop _).trans hLower)
  have hBase:max LW (max LA LV)≤L:=hLη.trans hηL
  have hRequest:max Ltop Lrequest≤L:=max_le
    ((le_max_left Ltop _).trans hLower)
    ((le_max_left Lrequest Lη).trans ((le_max_right Ltop _).trans hLower))
  have hW:=hWeighted L ((le_max_left _ _).trans hBase)
  have hCostSmall:=(hLA L ((le_max_left _ _).trans ((le_max_right _ _).trans hBase))).2
  have hStableSmall:=(hLV L ((le_max_right _ _).trans ((le_max_right _ _).trans hBase))).2
  have hηcoreAll:=hEtaCore L hηL
  obtain ⟨hL8,hL2,hEta,hHalf,hMargin,hMargins,hVMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacro⟩:=hNumerical
  refine ⟨L,hRequest,⟨hL8,hL2,hEta,hHalf,hMargin,hMargins,hVMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacro⟩,hGeneric,hW.1,hW.2.1,hW.2.2.1,?_,hFamilies⟩
  dsimp only [CurrentWeightedCapability]
  intro H tin S hH hH1 n N hnN htin hS hEnd hPreClock
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Tend:=tin+τ*S
  let Sf:=Tend/τ
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ 1 n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)
  let Z:=TransportedCanonicalReference.reference H (Ω 1)
  intro hcarrier hSame hbox hSupp hVariance Cinit Uinit θinit hUinit hDisk epsWeighted hEpsWeighted
    hRef hEntrance hWeighted hTerminal
  have hCurrent:=hW.2.2.2 hH hH1 hL8 hL2 hδ hδmax hrn (hrn32.trans (by norm_num : (1/32:ℝ)≤1/16))
    hnN (hMargin n) htin hS hEnd hPreClock Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit
    h1 hTop hpos hmass hc hμ hcarrier hSame hbox hSupp hVariance Cinit Uinit θinit hUinit hDisk
    epsWeighted hEpsWeighted hRef hEntrance hWeighted hTerminal
  have hConcentration:0<Tend→Concentration (Scales.eta q L n) rn C Sf ν un:=by
    intro hTend
    have hd:0<d:=Scales.d_pos q L n
    have hτ:0<τ:=Scales.tau_pos q L n
    have hSf:0<Sf:=div_pos hTend hτ
    have hη:0<η:=(hEta n).1
    have hηη:η<ηQuiet:=(hEta n).2.1
    have hη1:η≤1:=(hEta n).2.2.le
    have hTend1:Tend≤1:=hEnd.trans hH1
    have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):time 0 τ v∈Icc (0:ℝ) Tend:=by
      change 0+τ*v∈Icc (0:ℝ) Tend
      exact ⟨by simpa only [zero_add] using mul_nonneg hτ.le hv.1,
        by simpa only [zero_add,mul_comm] using (le_div_iff₀ hτ).mp hv.2⟩
    have hf:Flow.IsInvertibleRegularLagrangianFlowOn Tend (fun t=>canonicalVelocity (Ω 1 t)) (X 1) (Y 1):=
      (hflow 1).restrict hTend.le hEnd
    have htrT (k:ℕ) (hk:k≤N) (i:Fin 4):Flow.ExactTransportOn Tend (μ 1 k i) (μ0 1 k i) (X 1):=
      (htr 1 k hk i).restrict hEnd
    have hμT (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ 1 k i))
        (((volume:Measure ℝ).restrict (Icc 0 Tend)).prod (volume:Measure Plane)):=
      IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ 1 k hk i) hEnd
    have hZH:ContDiff ℝ 1 Z:=
      (TransportedCanonicalReference.bounds (M:=(eLpNorm (Ω0 1) 1 volume).toReal+
        (eLpNorm (Ω0 1) (ENNReal.ofReal q) volume).toReal) hH (by linarith only [hq])
        (hflow 1) (hΩtr 1) (hΩ1 1) (hΩTop 1) le_rfl).1
    have hTopNow (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):MemLp (μ 1 n i t) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf (htrT n hnN i) (hTop 1 n hnN i) t ht).1
    have hCent (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):
        Integrable (fun x:Plane=>μ 1 n i t x • x) volume ∧
        ‖centers (μ 1 n) i t-(Z t+(Scales.R L n:Plane))‖≤δ*Scales.R L n ∧
        centers (μ 1 n) i t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
      have hp:=ActiveTransportTransfer.properties_of_original_transport (hf.inverse_at t ht)
        (htrT n hnN i t ht) (memLp_one_iff_integrable.mp (h1 1 n hnN i)) (hpos 1 n hnN i)
      exact SourceProbabilityCentroidBall.centroid_mem_closedBall
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf (htrT n hnN i) (h1 1 n hnN i) t ht).1
        (hTopNow t ht i) hp.2.1 (hp.2.2.trans (hmass 1 n hnN i))
        (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier 1 t ht n hnN i)
    have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):
        centers (μ 1 n) i t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
      (hCent t ht i).2.2
    have hCore:Scales.a q L n/d=η:=by
      dsimp only [d,η,Scales.a]
      exact mul_div_cancel_left₀ _ (Scales.d_pos q L n).ne'
    let bInit:=fun i=>Cinit+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i
    let ν0:=fun i=>InitialClusterEnergy.translatedDensity η (d⁻¹ • bInit i)
    have hNormalized:=SourceNormalizedTransportC1.source_data hTend.le hd (Scales.Gamma_pos q L n)
      (Scales.a_pos q L n) (show τ=d^2/Scales.Gamma q L n from rfl)
      hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1 n) (μ0 1 n) (htrT n hnN)
      (hμT n hnN) bInit hDisk
    rw [hCore] at hNormalized
    have hNF:Flow.IsInvertibleRegularLagrangianFlowOn Sf un
        (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L n) (X 1))
        (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L n) (Y 1)):=hNormalized.1
    have hNT:∀i,Flow.ExactTransportOn Sf (ν i) (ν0 i)
        (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L n) (X 1)):=hNormalized.2.1
    have hNJ:=hNormalized.2.2.1
    have hProps:=hNormalized.2.2.2.2.1
    have huC:ContinuousOn (Function.uncurry un) (Icc (0:ℝ) Sf ×ˢ univ):=hNormalized.2.2.2.2.2.1
    obtain ⟨Us,hUs,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=hNormalized.2.2.2.2.2.2
    have huASM:AEStronglyMeasurable (Function.uncurry un)
        (((volume:Measure ℝ).restrict (Icc 0 Sf)).prod (volume:Measure Plane)):=by
      simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
        huC.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
          (measurableSet_Icc.prod MeasurableSet.univ)
    have hMom (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):=
      HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hf (μ 1) (μ0 1)
        htrT (hTop 1) 0 v (hTime v hv) (Z (time 0 τ v)) δ (hcarrier 1 _ (hTime v hv) n hnN)
    have hCenterMap (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):
        (fun i=>centers ν i v)=(fun i=>d⁻¹ • centers (μ 1 n) i (time 0 τ v)):=
      funext (fun i=>(hMom v hv i).2.2)
    obtain ⟨θ,hθ⟩:=SourceQuietChartPaths.exists_phase (axes q L n (μ 1)) (Icc (0:ℝ) Tend) (hbox 1)
    let AF:=fun v=>action q L n (μ 1) (time 0 τ v)
    let UF:=fun v=>unstable q L n (μ 1) (time 0 τ v)
    let VF:=fun v=>stable q L n (μ 1) (time 0 τ v)
    let ΞF:=fun v=>offset q L n (μ 1) (time 0 τ v)
    let ΘF:=fun v=>θ (time 0 τ v)
    have hCoord (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):|AF v-1|≤1/16 ∧ |UF v|≤1/16 ∧ |VF v|≤1/16 ∧
        ‖ΞF v‖≤1/16 ∧ axes q L n (μ 1) (time 0 τ v)=
          FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=hθ _ (hTime v hv)
    have hChartN (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):CenteredChart.axesCLM (fun i=>centers ν i v)=
        FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=by
      rw [hCenterMap v hv]
      have he:(fun i=>center (CanonicalSpatialRescaling.density d 1 (μ 1 n i (time 0 τ v))))=
          (fun i=>d⁻¹ • centers (μ 1 n) i (time 0 τ v)):=hCenterMap v hv
      rw [←he]
      exact (hCoord v hv).2.2.2.2
    have hsep (v:ℝ) (hv:v∈Icc (0:ℝ) Sf) (i j:Fin 4) (hij:i≠j):
        (1/2:ℝ)≤‖centers ν i v-centers ν j v‖:=by
      have hrec:=OffsetErrors.configuration_reconstruction (fun i=>centers ν i v)
      have hi:=congrFun hrec i
      have hj:=congrFun hrec j
      rw [hChartN v hv] at hi hj
      have he:centers ν i v-centers ν j v=
          CenteredGeometry.configuration (AF v) (UF v) (VF v) (ΘF v) (ΞF v) i-
          CenteredGeometry.configuration (AF v) (UF v) (VF v) (ΘF v) (ΞF v) j:=by
        rw [←hi,←hj]
        exact add_sub_add_left_eq_sub _ _ _
      rw [he]
      exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hCoord v hv).1 (hCoord v hv).2.1
        (hCoord v hv).2.2.1 (hCoord v hv).2.2.2.1).2.2 i j hij
    obtain ⟨hVC,hSlice,hGC,hHC,hDC,hReceive,hOpen,hV1,hG1,hReceive1⟩:=
      HierarchyNormalizedSourceRegularityC1.properties hTend hL8 hδ.le hδmax hrn hnN (hMargin n) strength
        hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT (hInit 1)
        (h1 1) (hTop 1) (hc 1) hμT Z hZH.contDiffOn.absolutelyContinuousOnInterval hZH.contDiffOn
        (hcarrier 1) hCenters
    have hSpatialTube (v:ℝ) (hv:v∈Icc (0:ℝ) Sf) (i:Fin 4) (x:Plane)
        (hx:x∈Metric.closedBall (centers ν i v) (2*rn)):=
      hReceive v hv i x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith : 2*rn<4*rn)))
    have hMaterialTube (v:ℝ) (hv:v∈Ioo (0:ℝ) Sf) (i:Fin 4) (x:Plane)
        (hx:x∈Metric.closedBall (centers ν i v) (2*rn)):=
      hReceive1 v hv i x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith : 2*rn<3*rn)))
    have hBudget:=hCurrent.1.2
    obtain ⟨hO,hBI,_⟩:=hBudget
    obtain ⟨hAm,hBm,hHm,hA0,hB0,hH0,hDA,hDB,hDH,_⟩:=
      LiteralSourceCoefficientBudgetC1.coefficient_certificates hrn hSf (by norm_num : (0:ℝ)<1/2)
        strength hNF hNT (fun i=>(hProps i).1 1) (fun i=>(hProps i).2.1) hNJ huASM hUs hspeed
        (fun v hv i j hji=>hsep v hv i j hji.symm) hVC
        (fun v hv=>(hSlice v hv).1) (fun v hv=>(hSlice v hv).2) hGC hHC hSpatialTube
        hOpen hG1 hMaterialTube hO hBI
    have hExtCap:ExtendedSourceRotationBudget.total Sf rn strength ν Vn O≤ENNReal.ofReal Cpaper:=
      ((hCurrent.2.2.2 Sf ⟨hSf.le,le_rfl⟩).2).le
    have hBounds:=ExtendedSourceRotationBudget.bounds_of_total hSf.le hPaper0.le strength ν Vn O
      hBI.aestronglyMeasurable hExtCap
    have hSigns (i:Fin 4):strength i^2=1:=by fin_cases i <;> norm_num [strength]
    have hSignSum:∑i:Fin 4,strength i=0:=by simp [strength,Fin.sum_univ_succ]
    have hInitial (i:Fin 4):=TranslatedDiskInitialConcentration.source_bounds hη hη1 (d⁻¹ • bInit i)
    have hTimeBound:(0:ℝ)+Sf≤η^(-1/2:ℝ):=by
      rw [zero_add]
      exact (div_le_div_of_nonneg_right hTend1 hτ.le).trans (hMargins.physicalTimeInSupportInterval n)
    have hFull:=hTechnical hη hηη hSf strength ν ν0 hSigns hSignSum hNF hNT
      (fun i=>(hProps i).1 1) (fun i=>(hProps i).1 ⊤)
      (fun i=>Eventually.of_forall fun x=>((hProps i).2.2.1 x).1)
      (fun i=>Eventually.of_forall fun x=>((hProps i).2.2.1 x).2)
      (fun i=>(hProps i).2.2.2) (fun i=>(hProps i).2.1) (fun i=>(hInitial i).1)
      (spre:=0) (by norm_num) hTimeBound
      (fun i=>by simpa only [ν0,CorrectedEnergyStatic.center,add_zero,mul_one] using
        ((hInitial i).2.2.2.2.2 0 (by norm_num)).1)
      (fun i=>Eventually.of_forall ((hInitial i).2.2.2.2.2 0 (by norm_num)).2)
      hNJ huC hUs hAo hCo hRange.le hspeed hmod hsep
      (fun i=>hVC.mono (fun p hp=>⟨hp.1,mem_univ _⟩))
      (fun i v hv=>(hSlice v hv).2.mono (fun x hx=>hReceive v hv i x hx))
      (fun i=>hGC.mono (fun p hp=>⟨hp.1,hReceive p.1 hp.1 i p.2 hp.2⟩))
      (fun i v hv x hx=>(hDC (v,x) ⟨hv,hReceive v hv i x hx⟩).1)
      (fun i=>hV1.mono (fun p hp=>hReceive1 p.1 hp.1 i p.2 hp.2))
      (fun i=>hG1.mono (fun p hp=>hReceive1 p.1 hp.1 i p.2 hp.2))
      (SourceExteriorNormIdentification.spatialNorm (2*rn) (centers ν) Vn)
      (SourceExteriorNormIdentification.materialNorm (2*rn) strength (centers ν) Vn)
      (SourceExteriorNormIdentification.hessianNorm (2*rn) (centers ν) Vn)
      hO hAm hBm hHm hA0 hB0 hH0 hBounds.2.2.2.1 hDA hDB hDH hBI hBounds.2.2.2.2.2
    simpa only [Concentration,zero_add,add_zero] using hFull
  refine ⟨⟨hCurrent,hConcentration⟩,?_⟩
  intro hTend
  have hCon:=hConcentration hTend
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hSf:0<Sf:=div_pos hTend hτ
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL8).le
  have hTend1:Tend≤1:=hEnd.trans hH1
  have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):time 0 τ v∈Icc (0:ℝ) Tend:=by
    change 0+τ*v∈Icc (0:ℝ) Tend
    exact ⟨by simpa only [zero_add] using mul_nonneg hτ.le hv.1,
      by simpa only [zero_add,mul_comm] using (le_div_iff₀ hτ).mp hv.2⟩
  have hf:Flow.IsInvertibleRegularLagrangianFlowOn Tend (fun t=>canonicalVelocity (Ω 1 t)) (X 1) (Y 1):=
    (hflow 1).restrict hTend.le hEnd
  have htrT (k:ℕ) (hk:k≤N) (i:Fin 4):Flow.ExactTransportOn Tend (μ 1 k i) (μ0 1 k i) (X 1):=
    (htr 1 k hk i).restrict hEnd
  have hμT (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ 1 k i))
      (((volume:Measure ℝ).restrict (Icc 0 Tend)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ 1 k hk i) hEnd
  have hTopNow (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):MemLp (μ 1 n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf (htrT n hnN i) (hTop 1 n hnN i) t ht).1
  have hProps (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):
      Integrable (μ 1 n i t) volume ∧ (∀ᵐx∂(volume:Measure Plane),0≤μ 1 n i t x) ∧
      (∫x:Plane,μ 1 n i t x)=1:=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hf.inverse_at t ht)
      (htrT n hnN i t ht) (memLp_one_iff_integrable.mp (h1 1 n hnN i)) (hpos 1 n hnN i)
    exact ⟨hp.1,hp.2.1,hp.2.2.trans (hmass 1 n hnN i)⟩
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):
      centers (μ 1 n) i t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (memLp_one_iff_integrable.mpr (hProps t ht i).1) (hTopNow t ht i) (hProps t ht i).2.1
      (hProps t ht i).2.2 (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier 1 t ht n hnN i)).2.2
  have hMom (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):=
    HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hf (μ 1) (μ0 1)
      htrT (hTop 1) 0 v (hTime v hv) (Z (time 0 τ v)) δ (hcarrier 1 _ (hTime v hv) n hnN)
  have hCenterMap (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):
      (fun i=>centers ν i v)=(fun i=>d⁻¹ • centers (μ 1 n) i (time 0 τ v)):=funext (fun i=>(hMom v hv i).2.2)
  obtain ⟨θ,hθ⟩:=SourceQuietChartPaths.exists_phase (axes q L n (μ 1)) (Icc (0:ℝ) Tend) (hbox 1)
  let AF:=fun v=>action q L n (μ 1) (time 0 τ v)
  let UF:=fun v=>unstable q L n (μ 1) (time 0 τ v)
  let VF:=fun v=>stable q L n (μ 1) (time 0 τ v)
  let ΞF:=fun v=>offset q L n (μ 1) (time 0 τ v)
  let ΘF:=fun v=>θ (time 0 τ v)
  have hCoord (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):|AF v-1|≤1/16 ∧ |UF v|≤1/16 ∧ |VF v|≤1/16 ∧
      ‖ΞF v‖≤1/16 ∧ axes q L n (μ 1) (time 0 τ v)=
        FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=hθ _ (hTime v hv)
  have hChartN (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):CenteredChart.axesCLM (fun i=>centers ν i v)=
      FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=by
    rw [hCenterMap v hv]
    have he:(fun i=>center (CanonicalSpatialRescaling.density d 1 (μ 1 n i (time 0 τ v))))=
        (fun i=>d⁻¹ • centers (μ 1 n) i (time 0 τ v)):=hCenterMap v hv
    rw [←he]
    exact (hCoord v hv).2.2.2.2
  have hRadius (t:ℝ) (ht:t∈Icc (0:ℝ) Tend):∀i,
      ‖centers (μ 1 n) i t-Vortex.centroid (centers (μ 1 n) 0 t) (centers (μ 1 n) 1 t)
        (centers (μ 1 n) 2 t) (centers (μ 1 n) 3 t)‖≤2*d:=by
    let v:=t/τ
    have hv:v∈Icc (0:ℝ) Sf:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hClock:time 0 τ v=t:=by dsimp only [time,v];field_simp;ring
    exact (SourceChartPhysicalRadiusC1.bound_at hd (fun i=>μ 1 n i t) (hTopNow t ht)
      (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hcarrier 1 t ht n hnN)
      (hCoord v hv).1 (hCoord v hv).2.1 (hCoord v hv).2.2.1 (hCoord v hv).2.2.2.1
      (by simpa only [ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hClock]
        using hChartN v hv)).2
  have hRefH:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm (Ω0 1) 1 volume).toReal+(eLpNorm (Ω0 1) (ENNReal.ofReal 3) volume).toReal)
    hH (by norm_num) (hflow 1) (hΩtr 1) (hΩ1 1) (hΩTop 1) le_rfl
  obtain ⟨_,_,hAAC,hUAC,hVAC,_,_,hStable,_,_⟩:=HierarchySourceStableBoundC1.bound
    hTend hTend1 hq hL8 hL2 hδ hδmax hCvar hrn (hrn32.trans (by norm_num : (1/32:ℝ)≤1/16)) hnN (hMargin n)
    hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT (hInit 1)
    (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1) hμT Z hRefH.1.continuous.continuousOn
    (hcarrier 1) hCenters hRadius hVariance Cinit Uinit θinit hUinit hDisk (hSupp 1)
    AF UF VF ΘF ΞF (fun v hv=>(hCoord v hv).1) (fun v hv=>(hCoord v hv).2.1)
    (fun v hv=>(hCoord v hv).2.2.1) (fun v hv=>(hCoord v hv).2.2.2.1) hChartN
  have hAction:=HierarchySourceActionIntegralC1.bound hTend hTend1 hq hL8 hL2 hδ hδmax hCvar hrn
    (hrn32.trans (by norm_num : (1/32:ℝ)≤1/16)) hnN (hMargin n)
    hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT (hInit 1)
    (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1) hμT Z hRefH.1.continuous.continuousOn
    (hcarrier 1) hCenters hRadius hVariance Cinit Uinit 0 θinit hDisk (hSupp 1)
    (fun v hv=>⟨AF v,UF v,VF v,ΘF v,ΞF v,(hCoord v hv).1,(hCoord v hv).2.1,
      (hCoord v hv).2.2.1,(hCoord v hv).2.2.2.1,hChartN v hv⟩)
  have hMid:=HierarchySourceMidpointScaleC1.bound hTend hTend1 hq hL8 hL2 hδ hδmax hCvar hnN
    hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT (hInit 1)
    (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1 n hnN) (hμT n hnN)
    Z (hcarrier 1) hCenters hRadius hVariance Cinit 1 Uinit 0 θinit hDisk
  have hFirst0:0≤Scales.h L^Scales.beta q:=(Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hVar0:0≤η^2/τ:=div_nonneg (sq_nonneg _) hτ.le
  have hRem0:0≤Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q):=
    mul_nonneg (Real.rpow_nonneg (Scales.h_pos L).le _) (Real.rpow_nonneg (Scales.R_pos L n).le _)
  have hCost0:0≤Scales.SourceErrorSmall.cost q L n:=add_nonneg (add_nonneg hFirst0 hVar0) hRem0
  have hFirst:Scales.h L^Scales.beta q≤Scales.SourceErrorSmall.cost q L n:=by
    dsimp only [Scales.SourceErrorSmall.cost]
    linarith only [hVar0,hRem0]
  have hPair:Scales.h L^Scales.beta q+η^2/τ≤Scales.SourceErrorSmall.cost q L n:=by
    dsimp only [Scales.SourceErrorSmall.cost,τ,η]
    linarith only [hRem0]
  have hImproved (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):
      |AF v-1|<1/32 ∧ |VF v|<1/32 ∧ ‖ΞF v‖<1/32 ∧
      C*SupportScale.polynomialRadius η v<rn/2 ∧
      ∀i:Fin 4,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centers ν i v) (rn/2)→ν i v y=0:=by
    have ht:=hTime v hv
    have hRot:=SourceNormalizedRotationBound.at_time hd hτ hf (htrT n hnN) (hTop 1 n hnN) ht
      (fun _=>Z (time 0 τ v)+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (hcarrier 1 _ ht n hnN) (AF v) (UF v) (VF v) (ΘF v) (ΞF v)
      (hCoord v hv).1 (hCoord v hv).2.1 (hCoord v hv).2.2.1 (hChartN v hv)
    have hA:|AF v-1|<1/32:=by
      rw [←hRot.1]
      have hb:0≤CA*(Scales.h L^Scales.beta q+η^2/τ):=mul_nonneg hCA (add_nonneg hFirst0 hVar0)
      calc
        _≤CA*(Scales.h L^Scales.beta q+η^2/τ)*(time 0 τ v):=(hAction.2.2.2.2 _ ht).2
        _≤CA*(Scales.h L^Scales.beta q+η^2/τ):=
          (mul_le_mul_of_nonneg_left (ht.2.trans hTend1) hb).trans_eq (mul_one _)
        _≤CA*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_left hPair hCA
        _≤K*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_right hCAK hCost0
        _<1/32:=hCostSmall n
    have hV:|VF v|<1/32:=(hStable v hv).trans_lt (hStableSmall n)
    have hOffset:=SourceNormalizedMidpointC1.at_time hd hf (htrT n hnN) (hTop 1 n hnN) ht
      (fun _=>Z (time 0 τ v)+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hcarrier 1 _ ht n hnN)
    have hXi:ΞF v=(CenteredChart.axesCLM (fun i=>centers ν i v)).2:=
      (congrArg Prod.snd (hChartN v hv)).symm
    have hX:‖ΞF v‖<1/32:=by
      rw [hXi,hOffset.2.2.2.1]
      calc
        _≤Cχ*Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q):=(hMid _ ht).2.1
        _≤Cχ*Scales.h L^Scales.beta q:=by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (Scales.ExteriorClockCosts.h_power_radius_le (q:=q) hL0
            (by norm_num : (0:ℝ)≤1) (mul_nonneg (by norm_num : (0:ℝ)≤5) (Scales.alpha_pos hq).le) n) hχ
        _≤Cχ*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_left hFirst hχ
        _≤K*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_right hχK hCost0
        _<1/32:=hCostSmall n
    have hDuration:v≤η^(-1/2:ℝ):=hv.2.trans
      ((div_le_div_of_nonneg_right hTend1 hτ.le).trans (hMargins.physicalTimeInSupportInterval n))
    have hCore:C*SupportScale.polynomialRadius η v<rn/2:=
      hCoreSmall _ (hηcoreAll n).1 (hηcoreAll n).2.1 v hv.1 hDuration
    refine ⟨hA,hV,hX,hCore,?_⟩
    intro i
    filter_upwards [(hCon.1 v hv i).2.2.2.2.2.2.1] with y hy
    exact fun hout=>hy (fun hin=>hout (Metric.closedBall_subset_closedBall hCore.le hin))
  refine ⟨⟨hAAC,hUAC,hVAC,hImproved,?_⟩,?_⟩
  · intro t ht
    let v:=t/τ
    have hv:v∈Icc (0:ℝ) Sf:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hClock:time 0 τ v=t:=by dsimp only [time,v];field_simp;ring
    have hPhysicalVar:(∑i,variance (μ 1 n i t))≤4*C*(Scales.a q L n)^2:=by
      have hOne (i:Fin 4):variance (μ 1 n i t)≤C*(Scales.a q L n)^2:=by
        have hh:=hCon.1 v hv i
        have hVN:variance (ν i v)≤C*η^2:=by linarith only [hh.2.1,hh.2.2.1]
        have hm:=SourceProbabilityMoments.variance_and_twentyFourth hd (hTopNow t ht i)
          (hcarrier 1 t ht n hnN i) (hProps t ht i).2.1
        have he:variance (ν i v)=(d⁻¹)^2*variance (μ 1 n i t):=by
          change variance (CanonicalSpatialRescaling.density d 1 (μ 1 n i (time 0 τ v)))=_
          rw [hClock]
          exact hm.2.2.1
        have hp:variance (μ 1 n i t)=d^2*variance (ν i v):=by
          rw [he,←mul_assoc,←mul_pow,mul_inv_cancel₀ hd.ne',one_pow,one_mul]
        calc
          _=d^2*variance (ν i v):=hp
          _≤d^2*(C*η^2):=mul_le_mul_of_nonneg_left hVN (sq_nonneg d)
          _=C*(Scales.a q L n)^2:=by dsimp only [d,η,Scales.a];ring
      have hh:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin 4)))=>hOne i)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_assoc] using hh
    refine ⟨hPhysicalVar,?_⟩
    intro i
    have hcS:=SourceCenteredCarrierScalingC1.properties (r:=rn/2) hd (hTopNow t ht i) (hcarrier 1 t ht n hnN i)
    have hNormHalf:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall
        (center (CanonicalSpatialRescaling.density d 1 (μ 1 n i t))) (rn/2)→
        CanonicalSpatialRescaling.density d 1 (μ 1 n i t) y=0:=by
      simpa only [ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hClock]
        using (hImproved v hv).2.2.2.2 i
    refine ⟨?_,hcS.2.2.2.mpr hNormHalf⟩
    change Integrable (fun x:Plane=>μ 1 n i t x • x) volume ∧
      Integrable (fun y:Plane=>ν i v y • y) volume ∧ centers ν i v=d⁻¹ • centers (μ 1 n) i t
    simpa only [ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hClock]
      using And.intro hcS.1 (And.intro hcS.2.1 hcS.2.2.1)
  · intro hCinit
    have hRefEq:=TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hTend hEnd
      (hflow 1) (hΩtr 1) (hΩ1 1) (hΩTop 1)
    have hCarrierT (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (k:ℕ) (hk:k≤N) (i:Fin 4):
        ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
          (TransportedCanonicalReference.reference Tend (Ω 1) t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ 1 k i t x=0:=by
      rw [hRefEq t ht]
      exact hcarrier 1 t ht k hk i
    have hDiskRn (i:Fin 4):μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
        ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i):=by
      rw [←hCinit]
      exact hDisk i
    have hMacroResult:=HierarchyQuietMacroCarrierFromChartC1.bound hTend hTend1 hq hL8 hL2 hδ hδmax hCvar hrn
      (hrn32.trans (by norm_num : (1/32:ℝ)≤1/16)) hnN (hMargin n) (hMacro n).1 (hMacro n).2
      hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT (hInit 1)
      (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1) hμT hCarrierT hVariance 1 Uinit 0 θinit hDiskRn
      (hSupp 1) (fun v hv=>⟨AF v,UF v,VF v,ΘF v,ΞF v,(hCoord v hv).1,(hCoord v hv).2.1,
        (hCoord v hv).2.2.1,(hCoord v hv).2.2.2.1,hChartN v hv⟩)
    intro t ht
    have hm:=hMacroResult t ht
    refine ⟨?_,?_⟩
    · simpa only [hRefEq t ht] using hm.1
    · intro i
      refine ⟨?_,?_⟩
      · simpa only [hRefEq t ht] using (hm.2 i).2.2.1
      · simpa only [hRefEq t ht] using (hm.2 i).2.2.2

end EulerLean.Patch.HierarchyQuietSelectedCurrentWeightedC1
