import EulerLean.Patch.HierarchySourceGlobalPhaseResidualC1
import EulerLean.Patch.HierarchySourceOffsetEquationC1
import EulerLean.Vortex.SourceShapeProjection

/-! Raw full-parameter jets on the SAME physical-zero real phase.
The existing full native age is retained. Actual centroid jets precede the
angle-free AUV derivative, true phase/offset jets precede product assembly,
and an explicit observed affine clock retains its tauObs/tau_j factor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceFullParameterJetC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField FullChartSmooth
open SourceOffsetProjection HierarchyNormalizedRemoteSplit HierarchySourceGlobalPhaseResidualC1
open scoped ENNReal Topology

def OffsetQueryData (q L tin s:ℝ) (n N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ s
    let u:=fun t=>canonicalVelocity (Ω t)
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d u
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t)
    ((∀y,Vn s y=velocity tin τ d V s y) ∧
      ∀i:Fin 4,
        Integrable (fun x:Plane=>μ n i t x • x) volume ∧
        Integrable (fun y:Plane=>ν i s y • y) volume ∧
        centers ν i s=d⁻¹ • centers (μ n) i t ∧
        Integrable (fun x:Plane=>μ n i t x • u t x) volume ∧
        Integrable (fun y:Plane=>ν i s y • un s y) volume ∧
        HasDerivAt (centroid (μ n i)) (centroidRate (μ n i) u t) t ∧
        HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s ∧
        centroidRate (ν i) un s=(τ/d) • centroidRate (μ n i) u t ∧
        deriv (centroid (ν i)) s-
          PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i=
        (τ/d) • (deriv (centroid (μ n i)) t-V t (centers (μ n) i t)-
          ∑l∈Finset.univ.erase i,(Scales.Gamma q L n*strength l) •
            kernel (centers (μ n) i t-centers (μ n) l t))) ∧
    let y:=fun z i=>centroid (ν i) z
    let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
    let yc:=fun i=>y s i-m
    let Xi:=fun z=>Loff (y z)
    let e:=fun i=>deriv (centroid (ν i)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
    let Hl:=centered tin τ d (lower q L n strength μ) s m
    let Hu:=centered tin τ d (upper q L N n strength μ) s m
    let rhs:=projected yc Hl+projected yc Hu+Loff e
    HasDerivAt y ((field (y s)+(fun i=>Vn s (y s i)))+e) s ∧
      HasDerivAt Xi rhs s ∧ deriv Xi s=rhs

def FullParameterJetData (q L δ tin S C Cres : ℝ) (n N : ℕ)
    (Ω : ℝ→Plane→ℝ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let H := tin+τ*S
  let s0 := tin/τ
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun s j=>centers ν j s
  let γ := fun s=>CenteredChart.axesCLM (y s)
  let ρ := fun t j=>CanonicalSpatialRescaling.density d 1 (μ n j t)
  let γp := fun t=>CenteredChart.axesCLM (fun j=>CorrectedEnergyStatic.center (ρ t j))
  (∀t∈Icc (0:ℝ) H,∀j,
    Integrable (fun x:Plane=>μ n j t x • x) volume ∧
    Integrable (fun x:Plane=>ρ t j x • x) volume ∧
    CorrectedEnergyStatic.center (ρ t j)=d⁻¹ • centroid (μ n j) t) ∧
  AbsolutelyContinuousOnInterval γp 0 H ∧ ContDiffOn ℝ 1 γp (Ioo 0 H) ∧
  ∃Φ:ℝ→ℝ,AbsolutelyContinuousOnInterval Φ 0 H ∧ ContinuousOn Φ (Icc 0 H) ∧
    Φ 0=Complex.arg (γp 0).1.1-SourceCommonPhasePaths.relativePhase (γp 0).1/2 ∧
    ContDiffOn ℝ 1 Φ (Ioo 0 H) ∧
    (∀t∈Icc (0:ℝ) H,
      (γp t).1.1=(‖(γp t).1.1‖:ℂ)*Reconstruction.phase (Φ t+SourceCommonPhasePaths.relativePhase (γp t).1/2) ∧
      (γp t).1.2=(‖(γp t).1.2‖:ℂ)*Reconstruction.phase (Φ t-SourceCommonPhasePaths.relativePhase (γp t).1/2)) ∧
    (∀t∈Ioo (0:ℝ) H,HasDerivAt Φ
      (((deriv (fun u=>(γp u).1.1) t/(γp t).1.1).im+
        (deriv (fun u=>(γp u).1.2) t/(γp t).1.2).im)/2) t) ∧
    let Θ:=fun s=>Φ (time tin τ s)
    AbsolutelyContinuousOnInterval Θ (-s0) S ∧ ContinuousOn Θ (Icc (-s0) S) ∧
    Θ (-s0)=Φ 0 ∧ ContDiffOn ℝ 1 Θ (Ioo (-s0) S) ∧
    (∀s∈Icc (-s0) S,
      (γ s).1.1=(‖(γ s).1.1‖:ℂ)*Reconstruction.phase (Θ s+SourceCommonPhasePaths.relativePhase (γ s).1/2) ∧
      (γ s).1.2=(‖(γ s).1.2‖:ℂ)*Reconstruction.phase (Θ s-SourceCommonPhasePaths.relativePhase (γ s).1/2)) ∧
    (∀s∈Icc (-s0) S,γ s=FullChartSmooth.inverseTuple
      ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
        ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2))) ∧
    (∀s∈Ioo (-s0) S,HasDerivAt Θ
      (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
        (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s) ∧
    (∀s∈Ioo (-s0) S,∀Z:Plane,
      (∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j (time tin τ s) x=0)→
      (∀j,centers (μ n) j (time tin τ s)∈Metric.closedBall
        (Z+(Scales.R L n:Plane)) (δ*Scales.R L n))→
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν j s) r→ν j s x=0)→
      (∀i j,j≠i→ell≤‖centers ν i s-centers ν j s‖)→
      (|deriv Θ s-coordinatePhaseRate
        (Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
          ActualSaddle.V (γ s).1.1 (γ s).1.2)|≤
        C*(‖(γ s).2‖^2+τ*Scales.h L^Scales.beta q+
          (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
            (∑j,CorrectedEnergyStatic.variance (ν j s)))) ∧
      let p : FullChartSmooth.Parameters :=
        ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
          ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2))
      let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
      let F:=fun x=>Vn s (m+x)
      let e:=fun j=>deriv (centroid (ν j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j
      let E:=(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑ j,CorrectedEnergyStatic.variance (ν j s))
      (∀j,Integrable (fun x:Plane=>ν j s x*‖x-centers ν j s‖^2) volume) ∧
      (∀j,Integrable (fun x:Plane=>ν j s x • un s x) volume) ∧
      HasDerivAt y (fun j=>centroidRate (ν j) un s) s ∧
      HasDerivAt Θ (coordinatePhaseRate p.1+SourceQuadraticPhaseDifference.phaseError p+
        SourcePhaseProjection.projected p F+HierarchySourcePhaseResidualC1.patch p e) s ∧
      deriv Θ s-coordinatePhaseRate p.1=SourceQuadraticPhaseDifference.phaseError p+
        SourcePhaseProjection.projected p F+HierarchySourcePhaseResidualC1.patch p e ∧
      |SourceQuadraticPhaseDifference.phaseError p|≤Cres*‖p.2.2‖^2 ∧
      |HierarchySourcePhaseResidualC1.patch p e|≤Cres*E) ∧
    ∀s∈Ioo (-s0) S,
      OffsetQueryData q L tin s n N Ω μ ∧
      let v:=fun i=>centroidRate (ν i) un s
      let gdot:=CenteredChart.axesCLM v
      let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
      let e:=fun i=>deriv (centroid (ν i)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
      let Hl:=HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.lower q L n strength μ) s m
      let Hu:=HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m
      let xdot:=SourceOffsetProjection.projected (fun i=>y s i-m) Hl+
        SourceOffsetProjection.projected (fun i=>y s i-m) Hu+SourceOffsetProjection.Loff e
      let pdot:FullChartSmooth.Parameters:=
        ((fderiv ℝ SourceShapeProjection.shapeMap (γ s)) gdot,
          ((((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
            (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2),xdot))
      let p:=fun z=>(SourceShapeProjection.shapeMap (γ z),(Θ z,SourceOffsetProjection.Loff (y z)))
      HasDerivAt p pdot s ∧ deriv p s=pdot ∧
      ∀tinObs τObs sObs:ℝ,time tinObs τObs sObs=time tin τ s→
        HasDerivAt (fun z=>p ((time tinObs τObs z-tin)/τ)) ((τObs/τ) • pdot) sObs


theorem exists_bound : ∃ Cres : ℝ, 0 < Cres ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {T q L δ S : ℝ} (_hT : 0 < T) (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L)
    (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    {n N : ℕ} (_hnN : n ≤ N) (_hS : 0 ≤ S) {tin : ℝ} (_htin : 0 ≤ tin)
    (_hEnd : tin+Scales.tau q L n*S ≤ T)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))),
    ((
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    (∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∀ θ₀ : ℝ, ∀ p : FullChartSmooth.Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1-θ₀| ≤ Real.pi/8 → ‖p.2.2‖ ≤ 1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple p →
      (∀ j, Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume) ∧
      HasDerivAt y (fun j => centroidRate (ν j) un s) s ∧
      ∃ v : FullChartSmooth.Parameters,
        HasDerivAt (fun z => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y z))) v s ∧
        ‖v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))‖ ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s))) ∧
        HasDerivAt (fun z => ForwardChart.meanAngle θ₀
          (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2) v.2.1 s ∧
        |v.2.1-coordinatePhaseRate p.1| ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s)))) ∧
    (0<tin+τ*S→
      (∀t∈Icc (0:ℝ) (tin+τ*S),CenteredChart.axesCLM
        (fun j=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density d 1 (μ n j t)))∈
          SourceQuietChartClosure.sourceBox)→
      HierarchySourceGlobalPhaseC1.GlobalPhaseData q L δ tin S C n N Ω μ)
    ) ∧
    (0<tin+Scales.tau q L n*S→
      (∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
        (fun j=>CorrectedEnergyStatic.center
          (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j t)))∈
          SourceQuietChartClosure.sourceBox)→
      GlobalPhaseResidualData q L δ tin S C Cres n N Ω μ)) ∧
    (0<tin+Scales.tau q L n*S→
      (∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
        (fun j=>CorrectedEnergyStatic.center
          (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j t)))∈
            SourceQuietChartClosure.sourceBox)→
      FullParameterJetData q L δ tin S C Cres n N Ω μ) :=by
  obtain ⟨Cres,hCres,C,hC,hGiven⟩:=HierarchySourceGlobalPhaseResidualC1.exists_bound
  refine ⟨Cres,hCres,C,hC,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  have hP:=hGiven hT hq hL hScale hδ hδmax hnN hS htin hEnd hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  refine ⟨hP,?_⟩
  intro hH hBox
  have hData:=hP.2 hH hBox
  dsimp only [HierarchySourceGlobalPhaseResidualC1.GlobalPhaseResidualData] at hData
  dsimp only [FullParameterJetData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let H:=tin+τ*S
  let s0:=tin/τ
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z j=>centers ν j z
  let γ:=fun z=>CenteredChart.axesCLM (y z)
  let ρ:=fun t j=>CanonicalSpatialRescaling.density d 1 (μ n j t)
  let γp:=fun t=>CenteredChart.axesCLM (fun j=>CorrectedEnergyStatic.center (ρ t j))
  have hMom:=hData.1
  have hγAC:=hData.2.1
  have hγD:=hData.2.2.1
  obtain ⟨Φ,hLift⟩:=hData.2.2.2
  have hΦAC:=hLift.1
  have hΦC:=hLift.2.1
  have hΦ0:=hLift.2.2.1
  have hΦD:=hLift.2.2.2.1
  have hPolar:=hLift.2.2.2.2.1
  have hΦJet:=hLift.2.2.2.2.2.1
  have hΘAC:=hLift.2.2.2.2.2.2.1
  have hΘC:=hLift.2.2.2.2.2.2.2.1
  have hΘ0:=hLift.2.2.2.2.2.2.2.2.1
  have hΘD:=hLift.2.2.2.2.2.2.2.2.2.1
  have hPolarN:=hLift.2.2.2.2.2.2.2.2.2.2.1
  have hChart:=hLift.2.2.2.2.2.2.2.2.2.2.2.1
  have hΘJet:=hLift.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hResidual:=hLift.2.2.2.2.2.2.2.2.2.2.2.2.2
  let Θ:=fun z=>Φ (time tin τ z)
  refine ⟨hMom,hγAC,hγD,Φ,hΦAC,hΦC,hΦ0,hΦD,hPolar,hΦJet,
    hΘAC,hΘC,hΘ0,hΘD,hPolarN,hChart,hΘJet,hResidual,?_⟩
  intro s hs
  have hτ:0<τ:=Scales.tau_pos q L n
  have hStart:time tin τ (-s0)=0:=by
    dsimp only [time,s0]
    rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
  have htH:time tin τ s∈Ioo (0:ℝ) H:=by
    constructor
    · rw [←hStart]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.1 hτ)
    · exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)
  have ht:time tin τ s∈Ioo (0:ℝ) T:=⟨htH.1,htH.2.trans_le hEnd⟩
  have hRaw:=HierarchySourceOffsetEquationC1.equation_at hT hnN hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop (hc n hnN) (hμ n hnN) ht
  have hRawH:OffsetQueryData q L tin s n N Ω μ:=hRaw
  refine ⟨hRawH,?_⟩
  let v:=fun i=>centroidRate (ν i) un s
  let gdot:=CenteredChart.axesCLM v
  let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
  let e:=fun i=>deriv (centroid (ν i)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
  let Hl:=HierarchyNormalizedRemoteSplit.centered tin τ d
    (HierarchyNormalizedRemoteSplit.lower q L n strength μ) s m
  let Hu:=HierarchyNormalizedRemoteSplit.centered tin τ d
    (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m
  let xdot:=SourceOffsetProjection.projected (fun i=>y s i-m) Hl+
    SourceOffsetProjection.projected (fun i=>y s i-m) Hu+SourceOffsetProjection.Loff e
  let pdot:FullChartSmooth.Parameters:=
    ((fderiv ℝ SourceShapeProjection.shapeMap (γ s)) gdot,
      ((((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
        (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2),xdot))
  let p:=fun z=>(SourceShapeProjection.shapeMap (γ z),(Θ z,SourceOffsetProjection.Loff (y z)))
  have hD (i:Fin 4):HasDerivAt (fun z=>y z i) (v i) s:=by
    exact (hRaw.1.2 i).2.2.2.2.2.2.1
  have hy:HasDerivAt y v s:=hasDerivAt_pi.mpr hD
  have hγ:HasDerivAt γ gdot s:=CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt s hy
  have hBoxAt:γ s∈SourceQuietChartClosure.sourceBox:=hBox _ (Ioo_subset_Icc_self htH)
  obtain ⟨pgeo,hpgeo,hξgeo,hGeo⟩:=hBoxAt
  have hDom:FullChartSmooth.inverseTuple pgeo∈ForwardChart.domain pgeo.2.1:=
    ForwardChart.inverseTuple_mem_domain pgeo.2.1 pgeo
      ⟨smallSaddleBox_subset_inverseSaddleDomain hpgeo,mem_univ _⟩
      (by simp only [sub_self,abs_zero];positivity)
  have hSmooth:ContDiffAt ℝ (⊤:ℕ∞) SourceShapeProjection.shapeMap (γ s):=by
    rw [hGeo]
    exact (ForwardChart.contDiffAt_forward pgeo.2.1 _ hDom).fst
  have hShape:HasDerivAt (fun z=>SourceShapeProjection.shapeMap (γ z))
      ((fderiv ℝ SourceShapeProjection.shapeMap (γ s)) gdot) s:=
    ((hSmooth.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt s hγ
  have hXi:HasDerivAt (fun z=>SourceOffsetProjection.Loff (y z)) xdot s:=hRaw.2.2.1
  have hFull:HasDerivAt p pdot s:=hShape.prodMk ((hΘJet s hs).prodMk hXi)
  refine ⟨hFull,hFull.deriv,?_⟩
  intro tinObs τObs sObs he
  change time tinObs τObs sObs=time tin τ s at he
  have hPoint:(time tinObs τObs sObs-tin)/τ=s:=by
    rw [he]
    simp only [time,add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hClock:HasDerivAt (fun z=>(time tinObs τObs z-tin)/τ) (τObs/τ) sObs:=by
    simpa only [time,mul_one,id_eq] using
      (((((hasDerivAt_id sObs).const_mul τObs).const_add tinObs).sub_const tin).div_const τ)
  have hAt:HasDerivAt p pdot ((time tinObs τObs sObs-tin)/τ):=by
    rw [hPoint]
    exact hFull
  exact hAt.scomp sObs hClock

end EulerLean.Patch.HierarchySourceFullParameterJetC1
