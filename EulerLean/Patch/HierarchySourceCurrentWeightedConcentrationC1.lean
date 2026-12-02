import EulerLean.Patch.HierarchyQuietOtherStopsC1
import EulerLean.Patch.HierarchySourceCurrentWeightedAllowanceC1

/-!
# Actual current weighted concentration at the SAME selected technical witness

Printed24,34--35. The fixed paper allowance chooses ONE existing Other
technical witness BEFORE Cvar/BRef. ONE all-later weighted threshold is
then followed by the quiet cofinal chooser LAST. Every quiet output and
all actual weighted outputs are retained at the SAME selected L.
Original physical-zero disks and genuine restrictions/normalization give
the actual concentration inputs; no technical/budget/jet certificate is
an ordinary input and no fresh GivenFull witness or age reset is used.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceCurrentWeightedConcentrationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SourceSaddleRateDifference MaterialStreamHessian
open HierarchySourceConcentrationC1 HierarchySourceCurrentWeightedDefectC1
open HierarchySourceCurrentWeightedTotalBudgetC1 HierarchySourceCurrentWeightedAllowanceC1
open scoped ENNReal Topology

theorem exists_constants {q Cfr hStar sEnt CW cw : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar) (hEnt:0≤sEnt) (hCW:0<CW) (hcw:0<cw)
    (c epsMargin δ r : ℝ) (hcsep : 0<c) (hcsepmax : c≤1/2)
    (hEpsMargin : 0<epsMargin) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    HierarchyQuietConcentrationC1.TechnicalData r Cpaper η₀ C ∧
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<epsMargin) ∧ Scales.distanceMarginSup q L<epsMargin ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<epsMargin ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
      (∀ {T : ℝ} (_hT : 0<T) (_hT1 : T≤1)
    {n N : ℕ} (_hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    ,
    let Z:=TransportedCanonicalReference.reference T Ω
    ∀ (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖)
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 8*C*(Scales.a q L n)^2)
    (Uinit θinit : ℝ) (_hUinit : |Uinit| ≤ 1/16)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ BRef*Scales.ReferenceBox.width q L n) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    AbsolutelyContinuousOnInterval O 0 S ∧
      Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ σ∈Icc (0:ℝ) S,
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ) ∧
        SourceRotationBudget.total σ r strength ν Vn O<C0 ∧
        ExtendedSourceRotationBudget.total σ r strength ν Vn O<ENNReal.ofReal C0) ∧
      Concentration (Scales.eta q L n) r C S ν un ∧
      AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
      AbsolutelyContinuousOnInterval V 0 S ∧
      (∀s∈Icc (0:ℝ) S,
        |A s-1|<1/32 ∧ |V s|<1/32 ∧ ‖ξ s‖<1/32 ∧
        C*SupportScale.polynomialRadius (Scales.eta q L n) s<r/2 ∧
        ∀j:Fin 4,∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (centers ν j s) (r/2)→ν j s x=0) ∧
    ∀t∈Icc (0:ℝ) T,
      ‖SourceMeanCenter.center (μ n) t-Z t-(Scales.R L n:Plane)‖≤δ*Scales.R L n/4 ∧
      (∑ j,variance (μ n j t))≤4*C*(Scales.a q L n)^2 ∧
      ∀j:Fin 4,
        (Integrable (fun x:Plane=>μ n j t x • x) volume ∧
          Integrable (fun y:Plane=>ν j (t/τ) y • y) volume ∧
          centers ν j (t/τ)=d⁻¹ • centers (μ n) j t) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ n) j t) (d*r)→μ n j t x=0) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L n:Plane))
          (3*δ*Scales.R L n/4)→μ n j t x=0) ∧
        SourceEssentialSupport.essentialSupport (μ n j t)⊆
          Metric.ball (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n)) ∧
      (∀n:ℕ,BRef*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*BRef)*Scales.ReferenceBox.width q L n<1/16) ∧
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
    ((((∀κ,AbsolutelyContinuousOnInterval (Ae κ) 0 S ∧ AbsolutelyContinuousOnInterval (Ue κ) 0 S ∧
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
      (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t)))) :=by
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
  obtain ⟨η₀,hη₀,hη01,C,hC,hTechnical,hOther⟩:=HierarchyQuietOtherStopsC1.exists_constants_with_allowance
    hq hCfr hCap c epsMargin δ r hcsep hcsepmax hEpsMargin hδ hδmax hr hrmax degrees
  let Cvar:=2*C
  let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
  have hCvar:0≤Cvar:=by dsimp only [Cvar];linarith only [hC]
  have hB:0≤BRef:=by
    have hShape:0<HierarchySourceStableBoundC1.shapeConstant:=
      (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
    have hX:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=(sq_nonneg _).trans (le_max_right _ _)
    dsimp only [BRef,HierarchyQuietUnstableFacesC1.referenceConstant,HierarchySourceStableBoundC1.stableConstant]
    positivity
  obtain ⟨Cr,hCr,Ccoef,hCcoef,hWeightedAll⟩:=HierarchySourceCurrentWeightedAllowanceC1.exists_threshold
  refine ⟨η₀,hη₀,hη01,C,hC,hTechnical,Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lbase
  obtain ⟨LW,hLW,hWeighted⟩:=hWeightedAll hq hCfr hStar0 hEnt hCW hcw
    Cvar BRef c hCvar hB hcsep hcsepmax Lbase
  obtain ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVMargin,hDistance,hTimeMargin,hBox,hStatic,hMacro,hQuiet⟩:=
    hOther (max Lbase LW)
  have hW:=hWeighted L ((le_max_right Lbase LW).trans hLower)
  refine ⟨L,(le_max_left Lbase LW).trans hLower,hL8,hL2,hEta,hMargin,hMargins,hVMargin,hDistance,
    hTimeMargin,hBox,hStatic,hMacro,hQuiet,hW.1,hW.2.1,hW.2.2.1,?_⟩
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
  have hCurrent:=hW.2.2.2 hH hH1 hL8 hL2 hδ hδmax hr (hrmax.trans (by norm_num : (1/32:ℝ)≤1/16))
    hnN (hMargin n) htin hS hEnd hPreClock Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit
    h1 hTop hpos hmass hc hμ hcarrier hSame hbox hSupp hVariance Cinit Uinit θinit hUinit hDisk
    epsWeighted hEpsWeighted hRef hEntrance hWeighted hTerminal
  refine ⟨hCurrent,?_⟩
  intro hTend
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hSf:0<Sf:=div_pos hTend hτ
  have hη:0<η:=(hEta n).1
  have hηη:η<η₀:=(hEta n).2.1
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
    HierarchyNormalizedSourceRegularityC1.properties hTend hL8 hδ.le hδmax hr hnN (hMargin n) strength
      hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT (hInit 1)
      (h1 1) (hTop 1) (hc 1) hμT Z hZH.contDiffOn.absolutelyContinuousOnInterval hZH.contDiffOn
      (hcarrier 1) hCenters
  have hSpatialTube (v:ℝ) (hv:v∈Icc (0:ℝ) Sf) (i:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν i v) (2*r)):=
    hReceive v hv i x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith : 2*r<4*r)))
  have hMaterialTube (v:ℝ) (hv:v∈Ioo (0:ℝ) Sf) (i:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν i v) (2*r)):=
    hReceive1 v hv i x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith : 2*r<3*r)))
  have hBudget:=hCurrent.1.2
  obtain ⟨hO,hBI,_⟩:=hBudget
  obtain ⟨hAm,hBm,hHm,hA0,hB0,hH0,hDA,hDB,hDH,_⟩:=
    LiteralSourceCoefficientBudgetC1.coefficient_certificates hr hSf (by norm_num : (0:ℝ)<1/2)
      strength hNF hNT (fun i=>(hProps i).1 1) (fun i=>(hProps i).2.1) hNJ huASM hUs hspeed
      (fun v hv i j hji=>hsep v hv i j hji.symm) hVC
      (fun v hv=>(hSlice v hv).1) (fun v hv=>(hSlice v hv).2) hGC hHC hSpatialTube
      hOpen hG1 hMaterialTube hO hBI
  have hExtCap:ExtendedSourceRotationBudget.total Sf r strength ν Vn O≤ENNReal.ofReal Cpaper:=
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
    (SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn)
    (SourceExteriorNormIdentification.materialNorm (2*r) strength (centers ν) Vn)
    (SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn)
    hO hAm hBm hHm hA0 hB0 hH0 hBounds.2.2.2.1 hDA hDB hDH hBI hBounds.2.2.2.2.2
  simpa only [Concentration,zero_add,add_zero] using hFull

end EulerLean.Patch.HierarchySourceCurrentWeightedConcentrationC1
