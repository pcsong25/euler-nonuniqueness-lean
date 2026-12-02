import EulerLean.Patch.HierarchySourceArcOutgoingInheritedDataUniformC1
import EulerLean.Vortex.GlobalOutgoing

/-! PRIVATE fixed positive entry reference, BEFORE all scales and histories.
ONE genuine angle-zero incoming orbit feeds the existing original-data arc
producer, retaining its entire physical header and all outgoing outputs.
The outgoing orbit is GIVEN and never selected again. No crossing/stopped
history, phase agreement, new radius compatibility or Main is inferred.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.FixedPositiveReferenceArcHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 MaterialStreamHessian Vortex ConfigurationField LogEnergyIntegrability
open HierarchySourceArcImpulseGrowthUniformC1 HierarchySourceArcOutgoingInheritedDataUniformC1
open scoped ENNReal Topology

/-- ENTIRE genuine incoming-source output, retained only as OUTPUT. -/
def IncomingReferenceData (hStar ε : ℝ) (u : ℝ→VortexState) : Prop :=
  u 0=Reconstruction.fromSaddle 1 hStar 0 0 ∧
  (∀t∈Ioi (-ε),u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t ∧
    Intrinsic.A (u t).1 (u t).2=1 ∧ ActualSaddle.V (u t).1 (u t).2=0 ∧
    0<ActualSaddle.U (u t).1 (u t).2 ∧ 1<Intrinsic.R (u t).1 (u t).2 ∧
    0<Intrinsic.C (u t).1 (u t).2 ∧ ActualSaddle.E (u t).1 (u t).2=2) ∧
  Intrinsic.R (u 0).1 (u 0).2=Outgoing.initialRadius hStar ∧
  (∀t∈Ici (0:ℝ),HasDerivAt (fun v=>Intrinsic.R (u v).1 (u v).2)
    (Outgoing.g (Intrinsic.R (u t).1 (u t).2)) t) ∧
  StrictMonoOn (fun t=>Intrinsic.R (u t).1 (u t).2) (Ici (0:ℝ)) ∧
  Tendsto (fun t=>Intrinsic.R (u t).1 (u t).2) atTop atTop ∧
  ∀r₁>Outgoing.initialRadius hStar,∃t>0,Intrinsic.R (u t).1 (u t).2=r₁ ∧
    HasDerivAt (fun v=>Intrinsic.R (u v).1 (u v).2) (Outgoing.g r₁) t ∧ 0<Outgoing.g r₁ ∧
    ∀s∈Ici (0:ℝ),Intrinsic.R (u s).1 (u s).2=r₁ →s=t

theorem exists_threshold {q K Cinit cGap δ hStar : ℝ} (hq : 3≤q)
    (hK : 16≤K) (hStar0 : 0<hStar) (hStarSmall : hStar<1/16)
    (hCinit : 1≤Cinit) (hcGap : 0<cGap) (hδ : 0<δ) (hδmax : δ≤1/64)
    {aOut:ℝ} (haOut:aOut<0) (uOut:ℝ→VortexState)
    (hOut:∀t∈Ioi aOut,uOut t∈Vortex.collisionFree ∧ HasDerivAt uOut (isolatedField (uOut t)) t)
    (hAOut:Intrinsic.A (uOut 0).1 (uOut 0).2=1)
    (hVOut:ActualSaddle.V (uOut 0).1 (uOut 0).2=0)
    (hCOut:0<Intrinsic.C (uOut 0).1 (uOut 0).2)
    (hROut:Intrinsic.R (uOut 0).1 (uOut 0).2=8*K^2) :
    ∃ ε>0,∃uRef:ℝ→VortexState,IncomingReferenceData hStar ε uRef ∧
    ∃ Ta>0,Intrinsic.R (uRef Ta).1 (uRef Ta).2=(8*K^2) ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (uRef t).1 (uRef t).2=(8*K^2) →t=Ta) ∧
    ∃ Tplus>Ta,∃ b>0,b<Ta ∧Ta+b<Tplus ∧
    ∃ δarc>0,∃ cstar>0,cstar≤1/8 ∧∃ Cstar≥4,
      (∀ y:Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
        (fun z=>centralState (uRef z).1 (uRef z).2))≤2*δarc →
        (∀ i j:Fin 4,i≠j →2*cstar≤‖y i-y j‖) ∧∀ i j:Fin 4,‖y i-y j‖≤2*Cstar) ∧
    let r:=cstar/16
    let C0:=HierarchySourceArcDefectC1.allowance cstar Cstar Tplus
    ∃ η₀>0,η₀<1 ∧∃ CArc≥1,∃ Cmatch>0,∃ entryTolerance>0,∃ Ctime>0,∃ Cstate>0,
    ∃ qSection:Circle,(qSection:Plane)=(uRef Ta).1/(uOut 0).1 ∧
      RotationNormalization.rotateState qSection (uOut 0)=uRef Ta ∧
      (∀p:Circle,RotationNormalization.rotateState p (uOut 0)=uRef Ta→p=qSection) ∧
      (∀s∈Ioi (max aOut ((-ε)-Ta)),uRef (Ta+s)=RotationNormalization.rotateState qSection (uOut s)) ∧
    ∃ Larc:ℝ,0≤Larc ∧∀ L:ℝ,Larc≤L →
      Real.log 8≤L ∧Real.log 2≤3*Scales.alpha q*L ∧
      Scales.ScaleMarginsAt q L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧Scales.eta q L n<η₀ ∧Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧
    ∀ {T tin:ℝ} (_hT:0<T) (_hT1:T≤1) (_htin:0≤tin)
      {n N:ℕ} (_hnN:n≤N) (_hEnd:tin+Scales.tau q L n*Tplus≤T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (_htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane), 0≤μ₀ k j x)
    (_hmass : ∀ k≤N, ∀ j, (∫ x:Plane,μ₀ k j x)=1)
    (_hCS : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (Z : ℝ→Plane) (_hZ : ContinuousOn Z (Icc tin (tin+Scales.tau q L n*Tplus)))
    (_hcarrier : ∀ t∈Icc tin (tin+Scales.tau q L n*Tplus), ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t∈Icc tin (tin+Scales.tau q L n*Tplus), ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n))
    (b0 : Fin 4→Plane)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] fun x=>DiskDensity.density (Scales.a q L n) (x-b0 i))
    (_hInitial : ∀ i, variance (μ n i tin)+(Scales.d q L n)^2*deficit (Scales.a q L n) (μ n i tin)
      ≤Cinit*(Scales.a q L n)^2)
    (_hInitial24 : ∀ i, (∫ x:Plane,μ n i tin x*‖x-center (μ n i tin)‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hInitialSupport : ∀ i,∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ n i tin))
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n))) →
          μ n i tin x=0)
    (_hSame : ∀ t∈Ioo tin (tin+Scales.tau q L n*Tplus), ∀ k∈(Finset.range (N+1)).erase n,∀ l:Fin 4,
      ∀ᵐ x ∂(volume:Measure Plane),μ k l t x≠0 →∀ j∈Finset.univ.erase l,∀ᵐ y ∂(volume:Measure Plane),
        μ k j t y≠0 →cGap*Scales.d q L k≤‖x-y‖),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
    ∀ Aentry Uentry Ventry θentry:ℝ,∀ ξentry:Plane,
      (Aentry,Uentry,Ventry)∈smallSaddleBox →‖ξentry‖≤1/16 →
      Yc 0=CenteredGeometry.configuration Aentry Uentry Ventry θentry ξentry →
      max (max |Aentry-1| (max |Uentry-hStar| |Ventry|)) ‖ξentry‖≤entryTolerance →
    let R:=SourceArcCenteredReference.reference (Circle.exp (θentry-0)) uRef
    let ρ:=Scales.SourceArcErrorSmall.errorBound q L cstar Cstar (8*(CArc+Cinit)) n
    let Δ:=(‖Yc 0-R 0‖+Tplus*ρ)*Real.exp ((3/cstar^2)*Tplus)
    ‖Yc 0-R 0‖≤Cmatch*max (max |Aentry-1| (max |Uentry-hStar| |Ventry|)) ‖ξentry‖ ∧
    Integrable (LiteralNormSourceSupport.budget r strength ν Vn 0)
      ((volume:Measure ℝ).restrict (Icc 0 Tplus)) ∧
    BddAbove (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) Tplus) ∧
    SourceRotationBudget.total Tplus r strength ν Vn 0<C0 ∧
    HierarchySourceArcConcentrationC1.Concentration η r CArc (tin/τ) Tplus ν un ∧
    (∀ s∈Icc (0:ℝ) Tplus,Metric.infDist (Yc s)
      (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (uRef z).1 (uRef z).2))≤δarc/2) ∧
    ∃ sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=(8*K^2) ∧
      (∃ g:ℝ,HasDerivAt (fun s=>SourceSectionRadius.radius (Yc s)) g sout ∧0<g) ∧
      (∀ s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Yc s)=(8*K^2) →s=sout) ∧
      |sout-Ta|≤Ctime*Δ ∧‖Yc sout-R Ta‖≤Cstate*Δ ∧
      let tout:=time tin τ sout
      let νout:=SourceNormalizationExteriorC1.components tout τ d (μ n)
      let yin:Configuration:=fun i=>centroid (ν i) sout
      let yout:Configuration:=fun i=>centroid (νout i) 0
      let cout:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tout
      let qOut:Circle:=Circle.exp (θentry-0)*qSection
      let zout:=SourceArcCenteredReference.reference qOut uOut 0
      let Ev0:=‖GeneralPairs.d₁ yout-GeneralPairs.d₁ zout‖+‖GeneralPairs.d₂ yout-GeneralPairs.d₂ zout‖
      let Em0:=‖GeneralPairs.m₁ yout-d⁻¹ • cout tout-GeneralPairs.m₁ zout‖+
        ‖GeneralPairs.m₂ yout-d⁻¹ • cout tout-GeneralPairs.m₂ zout‖
      (∀i,Integrable (fun x:Plane=>μ n i tout x • x) volume ∧
        Integrable (fun x:Plane=>ν i sout x • x) volume ∧
        Integrable (fun x:Plane=>νout i 0 x • x) volume ∧
        νout i 0=ν i sout ∧yout i=yin i ∧yout i=d⁻¹ •centroid (μ n i) tout) ∧
      cout tout=SourceMeanCenter.center (μ n) tout ∧
      d⁻¹ •cout tout=SourceRigidResidual.mean yin ∧
      tout/τ=tin/τ+sout ∧
      (0≤Cstate*Δ ∧Ev0≤4*(Cstate*Δ) ∧Em0≤2*(Cstate*Δ)) ∧
      (∀E:ℝ,max (η^2) (4*(Cstate*Δ))≤E→η^2≤E ∧Ev0≤E ∧Em0≤E) ∧
      (∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) Tplus,
        ArcStageGrowthData q L nPrev μ tin σ Cstar) ∧
      InheritedData q L n (μ n) tout CArc := by
  obtain ⟨ε,hε,uRef,hu0,hRef,hR0,hRad,hMono,hTend,hSections⟩ :=
    GlobalOutgoing.exists_source_orbit hStar 0 hStar0 hStarSmall
  have hIncoming : IncomingReferenceData hStar ε uRef :=
    ⟨hu0,hRef,hR0,hRad,hMono,hTend,hSections⟩
  have hZero : (0:ℝ)∈Ioi (-ε) := neg_neg_of_pos hε
  have hAt := hRef 0 hZero
  have hsnonneg := Real.sqrt_nonneg (hStar^2+16)
  have hsq := Real.sq_sqrt (show 0≤hStar^2+16 by positivity)
  have hsbound : Real.sqrt (hStar^2+16)<5 := by nlinarith
  have hsum : hStar+Real.sqrt (hStar^2+16)<8 := by linarith
  have hsum2 : (hStar+Real.sqrt (hStar^2+16))^2<64 := by
    nlinarith only [(sq_lt_sq₀ (show 0≤hStar+Real.sqrt (hStar^2+16) by positivity)
      (show (0:ℝ)≤8 by norm_num)).mpr hsum]
  have hInitialRadius : Outgoing.initialRadius hStar<4 := by
    unfold Outgoing.initialRadius
    nlinarith
  have hRadius : Intrinsic.R (uRef 0).1 (uRef 0).2<8*K^2 := by
    rw [hR0]
    nlinarith
  have hStarBound : |hStar|≤1/16 := by rw [abs_of_pos hStar0];exact hStarSmall.le
  have hArc := HierarchySourceArcOutgoingInheritedDataUniformC1.exists_threshold
    hq (neg_neg_of_pos hε) hCinit hcGap hδ hδmax uRef
    (fun t ht=>(hRef t ht).2.1) (fun t ht=>(hRef t ht).1)
    hAt.2.2.1 hAt.2.2.2.1 hAt.2.2.2.2.1 hAt.2.2.2.2.2.2.1 hRadius
    hStarBound hu0 haOut uOut hOut hAOut hVOut hCOut hROut
  exact ⟨ε,hε,uRef,hIncoming,hArc⟩

end EulerLean.Patch.FixedPositiveReferenceArcHelper
