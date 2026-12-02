import EulerLean.Patch.HierarchySourceArcOutgoingImpulseGrowthUniformC1
import EulerLean.Patch.SourceLogEnergyScaling
import EulerLean.Patch.SourceCenteredCarrierScalingC1

/-!
# Actual inherited physical concentration at the SAME outgoing entry

Printed23--25,35--36. ONE selected uniform arc witness retains its entire
constants, threshold, section, actual sout/tout and all impulse outputs.
Genuine current transport and weighted/log integrability precede inverse
normalization of its actual concentration. The SAME CArc and complete
physical age tout/tau give the outgoing variance/deficit, moment24 and
centered carrier data. No incoming budget/moment/support certificate,
zero deficit, fresh disk, age reset, new factory or scale is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcOutgoingInheritedDataUniformC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 MaterialStreamHessian Vortex ConfigurationField LogEnergyIntegrability
open HierarchySourceArcImpulseGrowthUniformC1
open scoped ENNReal Topology

/-- Actual inherited outgoing inputs only; never an incoming certificate. -/
def InheritedData (q L:ℝ) (n:ℕ) (μ:Fin 4→ℝ→Plane→ℝ) (tout C:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let a:=Scales.a q L n
  ∀i:Fin 4,
    let ρ:=CanonicalSpatialRescaling.density d 1 (μ i tout)
    Integrable (fun x:Plane=>μ i tout x • x) volume ∧
    Integrable (fun y:Plane=>ρ y • y) volume ∧
    center ρ=d⁻¹ •center (μ i tout) ∧
    Integrable (fun x:Plane=>μ i tout x*‖x-center (μ i tout)‖^2) volume ∧
    Integrable (fun y:Plane=>ρ y*‖y-center ρ‖^2) volume ∧
    Integrable (fun x:Plane=>μ i tout x*‖x-center (μ i tout)‖^24) volume ∧
    Integrable (fun y:Plane=>ρ y*‖y-center ρ‖^24) volume ∧
    Integrable (fun z:Plane×Plane=>logKernel (z.1-z.2)*μ i tout z.1*μ i tout z.2) (volume.prod volume) ∧
    Integrable (fun z:Plane×Plane=>logKernel (z.1-z.2)*ρ z.1*ρ z.2) (volume.prod volume) ∧
    Integrable (fun z:Plane×Plane=>logKernel (z.1-z.2)*DiskDensity.density a z.1*DiskDensity.density a z.2)
      (volume.prod volume) ∧
    Integrable (fun z:Plane×Plane=>logKernel (z.1-z.2)*DiskDensity.density η z.1*DiskDensity.density η z.2)
      (volume.prod volume) ∧
    deficit η ρ=deficit a (μ i tout) ∧
    0≤variance (μ i tout) ∧
    0≤(∫x:Plane,μ i tout x*‖x-center (μ i tout)‖^24) ∧
    variance (μ i tout)+d^2*deficit a (μ i tout)≤C*a^2 ∧
    (∫x:Plane,μ i tout x*‖x-center (μ i tout)‖^24)≤C*d^24*(η*(1+tout/τ))^8 ∧
    ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ i tout))
      (d*(C*SupportScale.polynomialRadius η (tout/τ)))→μ i tout x=0

theorem exists_threshold {q a Rout Cinit cGap δ hStar θref : ℝ} (hq : 3≤q)
    (ha : a<0) (hCinit : 1≤Cinit) (hcGap : 0<cGap) (hδ : 0<δ) (hδmax : δ≤1/64)
    (u : ℝ→VortexState) (hu : ∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2=1) (hV : ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU : 0<ActualSaddle.U (u 0).1 (u 0).2) (hC : 0<Intrinsic.C (u 0).1 (u 0).2)
    (hRout : Intrinsic.R (u 0).1 (u 0).2<Rout)
    (hStarBound : |hStar|≤1/16) (hu0 : u 0=Reconstruction.fromSaddle 1 hStar 0 θref)
    {aOut:ℝ} (haOut:aOut<0) (uOut:ℝ→VortexState)
    (hOut:∀t∈Ioi aOut,uOut t∈Vortex.collisionFree ∧ HasDerivAt uOut (isolatedField (uOut t)) t)
    (hAOut:Intrinsic.A (uOut 0).1 (uOut 0).2=1)
    (hVOut:ActualSaddle.V (uOut 0).1 (uOut 0).2=0)
    (hCOut:0<Intrinsic.C (uOut 0).1 (uOut 0).2)
    (hROut:Intrinsic.R (uOut 0).1 (uOut 0).2=Rout) :
    ∃ Ta>0,Intrinsic.R (u Ta).1 (u Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (u t).1 (u t).2=Rout →t=Ta) ∧
    ∃ Tplus>Ta,∃ b>0,b<Ta ∧Ta+b<Tplus ∧
    ∃ δarc>0,∃ cstar>0,cstar≤1/8 ∧∃ Cstar≥4,
      (∀ y:Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
        (fun z=>centralState (u z).1 (u z).2))≤2*δarc →
        (∀ i j:Fin 4,i≠j →2*cstar≤‖y i-y j‖) ∧∀ i j:Fin 4,‖y i-y j‖≤2*Cstar) ∧
    let r:=cstar/16
    let C0:=HierarchySourceArcDefectC1.allowance cstar Cstar Tplus
    ∃ η₀>0,η₀<1 ∧∃ CArc≥1,∃ Cmatch>0,∃ entryTolerance>0,∃ Ctime>0,∃ Cstate>0,
    ∃ qSection:Circle,(qSection:Plane)=(u Ta).1/(uOut 0).1 ∧
      RotationNormalization.rotateState qSection (uOut 0)=u Ta ∧
      (∀p:Circle,RotationNormalization.rotateState p (uOut 0)=u Ta→p=qSection) ∧
      (∀s∈Ioi (max aOut (a-Ta)),u (Ta+s)=RotationNormalization.rotateState qSection (uOut s)) ∧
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
    let R:=SourceArcCenteredReference.reference (Circle.exp (θentry-θref)) u
    let ρ:=Scales.SourceArcErrorSmall.errorBound q L cstar Cstar (8*(CArc+Cinit)) n
    let Δ:=(‖Yc 0-R 0‖+Tplus*ρ)*Real.exp ((3/cstar^2)*Tplus)
    ‖Yc 0-R 0‖≤Cmatch*max (max |Aentry-1| (max |Uentry-hStar| |Ventry|)) ‖ξentry‖ ∧
    Integrable (LiteralNormSourceSupport.budget r strength ν Vn 0)
      ((volume:Measure ℝ).restrict (Icc 0 Tplus)) ∧
    BddAbove (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) Tplus) ∧
    SourceRotationBudget.total Tplus r strength ν Vn 0<C0 ∧
    HierarchySourceArcConcentrationC1.Concentration η r CArc (tin/τ) Tplus ν un ∧
    (∀ s∈Icc (0:ℝ) Tplus,Metric.infDist (Yc s)
      (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (u z).1 (u z).2))≤δarc/2) ∧
    ∃ sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=Rout ∧
      (∃ g:ℝ,HasDerivAt (fun s=>SourceSectionRadius.radius (Yc s)) g sout ∧0<g) ∧
      (∀ s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Yc s)=Rout →s=sout) ∧
      |sout-Ta|≤Ctime*Δ ∧‖Yc sout-R Ta‖≤Cstate*Δ ∧
      let tout:=time tin τ sout
      let νout:=SourceNormalizationExteriorC1.components tout τ d (μ n)
      let yin:Configuration:=fun i=>centroid (ν i) sout
      let yout:Configuration:=fun i=>centroid (νout i) 0
      let cout:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tout
      let qOut:Circle:=Circle.exp (θentry-θref)*qSection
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
      InheritedData q L n (μ n) tout CArc :=by
  obtain ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η0,hη0,hη01,Ca,hCa,Cm,hCm,entryTol,hTol,
    Ctime,hCtime,Cstate,hCstate,qSection,hQcoeff,hQrotate,hQunique,hQorbit,Larc,hLarc,hAll⟩:=
    HierarchySourceArcOutgoingImpulseGrowthUniformC1.exists_threshold hq ha hCinit hcGap hδ hδmax
      u hu hfree hA hV hU hC hRout hStarBound hu0 haOut uOut hOut hAOut hVOut hCOut hROut
  refine ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η0,hη0,hη01,Ca,hCa,Cm,hCm,entryTol,hTol,
    Ctime,hCtime,Cstate,hCstate,qSection,hQcoeff,hQrotate,hQunique,hQorbit,Larc,hLarc,?_⟩
  intro L hLate
  obtain ⟨hL,hScale,hMargins,hEta,hMargin,hGiven⟩:=hAll L hLate
  refine ⟨hL,hScale,hMargins,hEta,hMargin,?_⟩
  intro T tin hT hT1 htin n N hnN hEnd Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
  dsimp only
  intro Aentry Uentry Ventry θentry ξentry hBox hξ hEntry hError
  obtain ⟨hMatch,hBI,hBB,hBudget,hCon,hTube,sout,hsout,hRadius,hTransverse,hUnique,hTimeError,hStateError,
    hMomOut,hAnchor,hMean,hAge,hErrorBounds,hLastE,hGrowth⟩:=
    hGiven hT hT1 htin hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop
      hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport
      hSame Aentry Uentry Ventry θentry ξentry hBox hξ hEntry hError
  refine ⟨hMatch,hBI,hBB,hBudget,hCon,hTube,sout,hsout,hRadius,hTransverse,hUnique,hTimeError,hStateError,
    hMomOut,hAnchor,hMean,hAge,hErrorBounds,hLastE,hGrowth,?_⟩
  dsimp only [InheritedData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let a0:=Scales.a q L n
  let tout:=time tin τ sout
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have ha0:0<a0:=Scales.a_pos q L n
  have hsoutC:sout∈Icc (0:ℝ) Tplus:=by
    constructor
    · linarith only [hsout.1,hbTa]
    · exact hsout.2.le.trans hRight.le
  have htStage:tout∈Icc tin (tin+τ*Tplus):=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hsoutC.1),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsoutC.2 hτ.le)⟩
  have ht:tout∈Icc (0:ℝ) T:=⟨htin.trans htStage.1,htStage.2.trans hEnd⟩
  change tout/τ=tin/τ+sout at hAge
  have hAgeSum:1+tin/τ+sout=1+tout/τ:=by rw [add_assoc,←hAge]
  have hCore:a0/d=η:=by
    dsimp only [a0,d,η,Scales.a]
    exact mul_div_cancel_left₀ _ hd.ne'
  have haEq:a0=d*η:=rfl
  intro i
  let μnow:=μ n i tout
  let ρ:=CanonicalSpatialRescaling.density d 1 μnow
  let rad:=Ca*SupportScale.polynomialRadius η (tout/τ)
  have hNow1:MemLp μnow 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (h1 n hnN i) tout ht).1
  have hNowTop:MemLp μnow ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (hTop n hnN i) tout ht).1
  have hProb:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at tout ht)
    (htr n hnN i tout ht) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)
  have hMass:(∫x:Plane,μnow x)=1:=hProb.2.2.trans (hmass n hnN i)
  have hCarrier:=hcarrier tout htStage n hnN i
  have hMom:=SourceCenteredCarrierScalingC1.properties (r:=rad) hd hNowTop hCarrier
  obtain ⟨hVP,hVN,hVE,hV0,_hVN0,h24P,h24N,h24E,h240,_h24N0⟩:=
    SourceProbabilityMoments.variance_and_twentyFourth hd hNowTop hCarrier hProb.2.1
  obtain ⟨hLP,hLN,hDP,hDN,hDE⟩:=
    SourceLogEnergyScaling.deficit_dilation hd ha0 hNow1 hNowTop hMass hCarrier
  have hDE0:deficit η ρ=deficit a0 μnow:=by
    rw [←hCore]
    exact hDE
  have hDN0:Integrable (fun z:Plane×Plane=>logKernel (z.1-z.2)*DiskDensity.density η z.1*DiskDensity.density η z.2)
      (volume.prod volume):=by simpa only [hCore] using hDN
  have hCi:=hCon.1 sout hsoutC i
  have hBudgetN:variance ρ+deficit η ρ≤Ca*η^2:=hCi.2.2.1
  have hMomentN:(∫y:Plane,ρ y*‖y-center ρ‖^24)≤Ca*(η*(1+tout/τ))^8:=by
    rw [←hAgeSum]
    exact hCi.2.2.2.2.2.1
  have hCancel2:d^2*(d⁻¹)^2=1:=by rw [←mul_pow,mul_inv_cancel₀ hd.ne',one_pow]
  have hCancel24:d^24*(d⁻¹)^24=1:=by rw [←mul_pow,mul_inv_cancel₀ hd.ne',one_pow]
  have hBudget:variance μnow+d^2*deficit a0 μnow≤Ca*a0^2:=by
    calc
      _=d^2*(variance ρ+deficit η ρ):=by
        rw [hVE,hDE0,mul_add,←mul_assoc,hCancel2,one_mul]
      _≤d^2*(Ca*η^2):=mul_le_mul_of_nonneg_left hBudgetN (sq_nonneg d)
      _=Ca*a0^2:=by rw [haEq];ring
  have hMoment:(∫x:Plane,μnow x*‖x-center μnow‖^24)≤Ca*d^24*(η*(1+tout/τ))^8:=by
    calc
      _=d^24*(∫y:Plane,ρ y*‖y-center ρ‖^24):=by
        rw [h24E,←mul_assoc,hCancel24,one_mul]
      _≤d^24*(Ca*(η*(1+tout/τ))^8):=
        mul_le_mul_of_nonneg_left hMomentN (pow_nonneg hd.le 24)
      _=Ca*d^24*(η*(1+tout/τ))^8:=by ring
  have hCarrierN:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center ρ) rad→ρ y=0:=by
    dsimp only [rad]
    rw [hAge]
    exact hCi.2.2.2.2.2.2.1
  have hCarrierP:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μnow) (d*rad)→μnow x=0:=
    hMom.2.2.2.mpr hCarrierN
  exact ⟨hMom.1,hMom.2.1,hMom.2.2.1,hVP,hVN,h24P,h24N,hLP,hLN,hDP,hDN0,hDE0,hV0,h240,
    hBudget,hMoment,hCarrierP⟩

end EulerLean.Patch.HierarchySourceArcOutgoingInheritedDataUniformC1
