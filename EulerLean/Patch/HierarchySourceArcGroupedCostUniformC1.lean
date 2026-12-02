import EulerLean.Patch.HierarchySourceArcOutgoingInheritedDataUniformC1

/-!
# Actual closed grouped cost on the SAME uniform bounded arc

Printed43--44,48. ONE uniform inherited-entry producer retains its full
threshold, section, selected exit, original ages and every preceding output.
Actual current probabilities and BOTH first moments precede physical
geometry and closed carrier scaling. Both neutral products and ALL actual
variances are bounded directly at every CLOSED query, including index zero.
No interior jet, signed-moment inversion, new scale or cap is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcGroupedCostUniformC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 Vortex ConfigurationField
open HierarchySourceArcImpulseGrowthUniformC1 HierarchySourceArcOutgoingInheritedDataUniformC1
open scoped ENNReal Topology

/-- Actual closed-query outputs, never an incoming cost or moment certificate. -/
def GroupedCostData (q L:ℝ) (n:ℕ) (μ:Fin 4→ℝ→Plane→ℝ) (tin Cstar σ:ℝ):Prop:=
  let d:=Scales.d q L n
  let t:=time tin (Scales.tau q L n) σ
  let b:=fun i=>center (μ i t)
  let ρ:=fun i=>CanonicalSpatialRescaling.density d 1 (μ i t)
  let c:=SourceRigidResidual.mean b
  let cost:=‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
    ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+∑i:Fin 4,variance (μ i t)
  (∀i,Integrable (fun x:Plane=>μ i t x • x) volume ∧
    Integrable (fun y:Plane=>ρ i y • y) volume ∧ center (ρ i)=d⁻¹ •b i ∧
    Integrable (fun x:Plane=>μ i t x*‖x-b i‖^2) volume ∧
    0≤variance (μ i t) ∧ variance (μ i t)≤d^2) ∧
  (∀i j:Fin 4,‖b i-b j‖≤2*Cstar*d) ∧
  ‖GeneralPairs.q b‖≤2*Cstar*d ∧
  (‖GeneralPairs.m₁ b-c‖=‖GeneralPairs.q b‖/2 ∧ ‖GeneralPairs.m₂ b-c‖=‖GeneralPairs.q b‖/2) ∧
  (‖GeneralPairs.m₁ b-c‖≤Cstar*d ∧ ‖GeneralPairs.m₂ b-c‖≤Cstar*d) ∧
  (∑i:Fin 4,variance (μ i t))≤4*d^2 ∧ cost≤(12*Cstar^2+4)*d^2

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
      InheritedData q L n (μ n) tout CArc ∧
      ∀σ∈Icc (0:ℝ) Tplus,GroupedCostData q L n (μ n) tin Cstar σ :=by
  obtain ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η0,hη0,hη01,Ca,hCa,Cm,hCm,entryTol,hTol,
    Ctime,hCtime,Cstate,hCstate,qSection,hQcoeff,hQrotate,hQunique,hQorbit,Larc,hLarc,hAll⟩:=
    HierarchySourceArcOutgoingInheritedDataUniformC1.exists_threshold hq ha hCinit hcGap hδ hδmax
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
    hMomOut,hAnchor,hMean,hAge,hErrorBounds,hLastE,hGrowth,hInherited⟩:=
    hGiven hT hT1 htin hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop
      hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport
      hSame Aentry Uentry Ventry θentry ξentry hBox hξ hEntry hError
  refine ⟨hMatch,hBI,hBB,hBudget,hCon,hTube,sout,hsout,hRadius,hTransverse,hUnique,hTimeError,hStateError,
    hMomOut,hAnchor,hMean,hAge,hErrorBounds,hLastE,hGrowth,hInherited,?_⟩
  intro σ hσ
  dsimp only [GroupedCostData]
  classical
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ σ
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let bnow:=fun i=>center (μ n i t)
  let ynow:=fun i=>center (ν i σ)
  let c0:=SourceRigidResidual.mean bnow
  let Yc:=fun v i=>centers ν i v-SourceRigidResidual.mean (fun j=>centers ν j v)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hCs0:0≤Cs:=by linarith only [hCs]
  have htStage:t∈Icc tin (tin+τ*Tplus):=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hσ.1),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 hτ.le)⟩
  have ht:t∈Icc (0:ℝ) T:=⟨htin.trans htStage.1,htStage.2.trans hEnd⟩
  have hNow1 (i:Fin 4):MemLp (μ n i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (h1 n hnN i) t ht).1
  have hNowTop (i:Fin 4):MemLp (μ n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (hTop n hnN i) t ht).1
  have hProb (i:Fin 4):=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
    (htr n hnN i t ht) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)
  have hMass (i:Fin 4):(∫x:Plane,μ n i t x)=1:=(hProb i).2.2.trans (hmass n hnN i)
  have hMom (i:Fin 4):=SourceCenteredCarrierScalingC1.properties (r:=(1:ℝ)) hd
    (hNowTop i) (hcarrier t htStage n hnN i)
  have hY (i:Fin 4):ynow i=d⁻¹ • bnow i:=(hMom i).2.2.1
  have hPhysical (i:Fin 4):bnow i=d • ynow i:=by
    rw [hY,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hGeometry:=hGeom (Yc σ) ((hTube σ hσ).trans (by linarith only [hδa]))
  have hDiff (i j:Fin 4):Yc σ i-Yc σ j=ynow i-ynow j:=by
    dsimp only [Yc,ynow,ClusterCorrectedTransport.centers]
    rw [sub_sub_sub_comm,sub_self,sub_zero]
  have hDiam (i j:Fin 4):‖bnow i-bnow j‖≤2*Cs*d:=by
    rw [hPhysical,hPhysical,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    have hh:=hGeometry.2 i j
    rw [hDiff] at hh
    exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq (by ring)
  have hQ:GeneralPairs.q bnow=((bnow 0-bnow 1)+(bnow 2-bnow 3))/2:=by
    dsimp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂];ring
  have hQBound:‖GeneralPairs.q bnow‖≤2*Cs*d:=by
    rw [hQ,norm_div]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact ((norm_add_le _ _).trans (add_le_add (hDiam 0 1) (hDiam 2 3))).trans_eq (by ring)
  have hMid1:GeneralPairs.m₁ bnow-c0=GeneralPairs.q bnow/2:=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c0,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMid2:GeneralPairs.m₂ bnow-c0=-(GeneralPairs.q bnow/2):=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c0,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMidBound1:‖GeneralPairs.m₁ bnow-c0‖≤Cs*d:=by
    rw [hMid1,norm_div];norm_num only [Complex.norm_ofNat]
    linarith only [hQBound]
  have hMidBound2:‖GeneralPairs.m₂ bnow-c0‖≤Cs*d:=by
    rw [hMid2,norm_neg,norm_div];norm_num only [Complex.norm_ofNat]
    linarith only [hQBound]
  have hRsmall:c/16≤1:=by linarith only [hcmax]
  have hCore (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (bnow i) d→μ n i t x=0:=by
    have hCi:=hCon.1 σ hσ i
    have hRad:Ca*SupportScale.polynomialRadius (Scales.eta q L n) (tin/τ+σ)≤1:=
      (hCi.2.2.2.2.2.2.2.1.trans hCi.2.2.2.2.2.2.2.2.le).trans hRsmall
    have hN:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (ν i σ)) (1:ℝ)→ν i σ x=0:=by
      filter_upwards [hCi.2.2.2.2.2.2.1] with x hx
      intro hn
      apply hx
      exact fun hi=>hn (Metric.closedBall_subset_closedBall hRad hi)
    simpa only [mul_one] using (hMom i).2.2.2.mpr hN
  have hSquareI (i:Fin 4):Integrable (fun x:Plane=>μ n i t x*‖x-bnow i‖^2) volume:=
    (PairVariance.integrable_centered_moments (hNowTop i) (hcarrier t htStage n hnN i) (bnow i)).2.2
  have hVar (i:Fin 4):0≤variance (μ n i t) ∧variance (μ n i t)≤d^2:=by
    have hPos:∀ᵐx∂(volume:Measure Plane),0≤μ n i t x:=(hProb i).2.1
    have hBound:∀ᵐx∂(volume:Measure Plane),μ n i t x*‖x-bnow i‖^2≤μ n i t x*d^2:=by
      filter_upwards [hPos,hCore i] with x hx hcx
      by_cases hin:x∈Metric.closedBall (bnow i) d
      · have hn:‖x-bnow i‖≤d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hx
      · simp only [hcx hin,zero_mul,le_refl]
    refine ⟨integral_nonneg_of_ae (hPos.mono fun x hx=>mul_nonneg hx (sq_nonneg _)),?_⟩
    have hh:=integral_mono_ae (hSquareI i)
      ((memLp_one_iff_integrable.mp (hNow1 i)).mul_const _) hBound
    simpa only [variance,bnow,integral_mul_const,hMass i,one_mul] using hh
  have hSumVar:(∑i:Fin 4,variance (μ n i t))≤4*d^2:=by
    calc
      _≤∑i:Fin 4,d^2:=Finset.sum_le_sum fun i _=>(hVar i).2
      _=4*d^2:=by simp
  have hProduct (i j:Fin 4) (hMid:‖(bnow i+bnow j)/2-c0‖≤Cs*d):
      ‖bnow i-bnow j‖*(‖(bnow i+bnow j)/2-c0‖+‖bnow i-bnow j‖)≤6*Cs^2*d^2:=
    (mul_le_mul (hDiam i j) (add_le_add hMid (hDiam i j))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hCost:‖GeneralPairs.d₁ bnow‖*(‖GeneralPairs.m₁ bnow-c0‖+‖GeneralPairs.d₁ bnow‖)+
      ‖GeneralPairs.d₂ bnow‖*(‖GeneralPairs.m₂ bnow-c0‖+‖GeneralPairs.d₂ bnow‖)+
      (∑i:Fin 4,variance (μ n i t))≤(12*Cs^2+4)*d^2:=
    (add_le_add (add_le_add (hProduct 0 2 hMidBound1) (hProduct 1 3 hMidBound2)) hSumVar).trans_eq (by ring)
  refine ⟨fun i=>⟨(hMom i).1,(hMom i).2.1,(hMom i).2.2.1,hSquareI i,(hVar i).1,(hVar i).2⟩,
    hDiam,hQBound,⟨?_,?_⟩,⟨hMidBound1,hMidBound2⟩,hSumVar,hCost⟩
  · change ‖GeneralPairs.m₁ bnow-c0‖=‖GeneralPairs.q bnow‖/2
    rw [hMid1,norm_div];norm_num only [Complex.norm_ofNat]
  · change ‖GeneralPairs.m₂ bnow-c0‖=‖GeneralPairs.q bnow‖/2
    rw [hMid2,norm_neg,norm_div];norm_num only [Complex.norm_ofNat]

end EulerLean.Patch.HierarchySourceArcGroupedCostUniformC1
