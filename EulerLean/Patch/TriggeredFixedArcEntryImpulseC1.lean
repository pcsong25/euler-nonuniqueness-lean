import EulerLean.Patch.FixedPositiveReferenceArcC1
import EulerLean.Patch.TriggeredHierarchySourceBoxImpulseGrowthC1

/-!
# PRIVATE original-triggered physical-zero to fixed-arc impulse

Source printed43--46: actual original balanced tags supply zero initial impulse;
the SAME given outgoing orbit/reference packet supplies its genuine arc growth.
No crossing, later zero impulse, stage coverage or weighted forcing is inferred.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredFixedArcEntryImpulseHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 MaterialStreamHessian Vortex ConfigurationField LogEnergyIntegrability
open HierarchySourceArcImpulseGrowthUniformC1 HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Receiver k, donor k+1: H uses R_k, and tau/p also use k. -/
theorem receiver_donor_impulse_clock (q L:ℝ) (k:ℕ):
    Scales.tau q L k*Scales.R L k*
      (256*Scales.h L^Scales.beta q*Scales.R L k^(Scales.nu q-3))=
        256*(Scales.positionRatio q L k)^2:=by
  have hGamma:Scales.Gamma q L k=Scales.h L^Scales.beta q*Scales.R L k^Scales.nu q:=by
    rw [Scales.Gamma_eq_exp]
    simp only [Scales.h,Scales.R,←Real.exp_mul,←Real.exp_add]
    congr 1
    ring
  rw [Scales.tau,Scales.positionRatio,hGamma,
    Real.rpow_sub (Scales.R_pos L k)]
  norm_cast
  have hR:Scales.R L k≠0:=(Scales.R_pos L k).ne'
  have hH:Scales.h L^Scales.beta q≠0:=
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).ne'
  have hNu:Scales.R L k^Scales.nu q≠0:=
    (Real.rpow_pos_of_pos (Scales.R_pos L k) _).ne'
  field_simp

private theorem prefix_arc_scalar {X M a b A C:ℝ} (hX:0≤X) (hM:0≤M)
    (ha:0≤a) (hb:0≤b) (h52:52≤C) (hA:A≤C) (hA0:0≤A):
    (52*X*a*Real.exp (M*a)+X*A*b)*Real.exp (M*b)≤
      C*X*(a+b)*Real.exp (M*(a+b)):=by
  have he:1≤Real.exp (M*a):=Real.one_le_exp (mul_nonneg hM ha)
  have hFirst:52*X*a≤C*X*a:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h52 hX) ha
  have hSecond:X*A*b≤C*X*b:=by nlinarith only [mul_nonneg hX hb, mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hX hb)]
  have hInside:52*X*a*Real.exp (M*a)+X*A*b≤C*X*(a+b)*Real.exp (M*a):=by
    calc
      _ ≤ (52*X*a+X*A*b)*Real.exp (M*a):=by
        nlinarith only [mul_nonneg (show 0≤X*A*b by positivity) (sub_nonneg.mpr he)]
      _ ≤ (C*X*a+C*X*b)*Real.exp (M*a):=mul_le_mul_of_nonneg_right
        (add_le_add hFirst hSecond) (Real.exp_pos _).le
      _ = _:=by ring
  calc
    _ ≤ (C*X*(a+b)*Real.exp (M*a))*Real.exp (M*b):=
      mul_le_mul_of_nonneg_right hInside (Real.exp_pos _).le
    _ = _:=by rw [mul_assoc,←Real.exp_add];congr 2;ring

/-- The full true original-prefix output precedes the new full-age estimate.
All supplied data below are ordinary original family/history or stopped geometry.
-/
def TriggeredEntryData (q L δ Tplus Centry:ℝ) (n N:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (tin:ℝ):Prop:=
  ∀{B:ℝ} {hq0:1<q} (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (_he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ),
    μ=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ→
  ∀nPrev:ℕ,n=nPrev+1→∀Z:ℝ→Plane,
    (∀t∈Icc (0:ℝ) tin,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)→
    (∀t∈Icc (0:ℝ) tin,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ n i t)) (Scales.d q L n)→μ n i t x=0)→
    (∀t∈Icc (0:ℝ) tin,∃a:FullChartSmooth.Parameters,a.1∈smallSaddleBox ∧‖a.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (μ n i t)))=FullChartSmooth.inverseTuple a)→
  let Γ:=Scales.Gamma q L n
  let d:=Scales.d q L n
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ n)
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  let M:=64*Scales.h L^Scales.beta q
  let ξ:=fun t=>(CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ n i t)))).2
  (Integrable (fun x:Plane=>ω 0 x • x) volume ∧ I 0=0 ∧
    ∀t∈Icc (0:ℝ) tin,
      (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
        Integrable (fun y:Plane=>CanonicalSpatialRescaling.density d 1 (μ n i t) y • y) volume ∧
        center (CanonicalSpatialRescaling.density d 1 (μ n i t))=d⁻¹ •center (μ n i t)) ∧
      I t=(2*Γ*d) • ξ t ∧
      ‖I t‖≤52*H*Γ*d^2*t*Real.exp (M*t) ∧
      ‖ξ t‖≤26*H*d*t*Real.exp (M*t)) ∧
  ∀σ∈Icc (0:ℝ) Tplus,
    ‖I (time tin (Scales.tau q L n) σ)‖≤
      Centry*H*Γ*d^2*(time tin (Scales.tau q L n) σ)*
        Real.exp (M*(time tin (Scales.tau q L n) σ))

private theorem triggered_entry_at {q L δ Tplus Cstar tin:ℝ} {n N:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (htin:0≤tin) (htin1:tin≤1) (hnN:n≤N)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ)
    (hArc:∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) Tplus,
      ArcStageGrowthData q L nPrev μ tin σ Cstar):
    TriggeredEntryData q L δ Tplus (max 52 (12*Cstar^2+4)) n N μ tin:=by
  intro B hq0 p v e he ψ hμ nPrev hn Z hcarrier hCore hChart
  subst μ
  subst n
  dsimp only
  have hPrefix:=TriggeredHierarchySourceBoxImpulseGrowthC1.bound hq hL hScale hδ hδmax
    htin htin1 p v he ψ hnN Z hcarrier hCore hChart
  refine ⟨hPrefix,?_⟩
  intro σ hσ
  have hStart:tin∈Icc (0:ℝ) tin:=⟨htin,le_rfl⟩
  have hBefore:=(hPrefix.2.2 tin hStart).2.2.1
  have hAfter:=hArc nPrev rfl σ hσ
  dsimp only [ArcStageGrowthData] at hAfter
  have hhPow:=Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)
  have hRPow:=Real.rpow_pos_of_pos (Scales.R_pos L nPrev) (Scales.nu q-3)
  have hΓ:=Scales.Gamma_pos q L (nPrev+1)
  have hX:0≤256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)*
      Scales.Gamma q L (nPrev+1)*(Scales.d q L (nPrev+1))^2:=by
    positivity
  have hM:0≤64*Scales.h L^Scales.beta q:=by positivity
  have hb:0≤Scales.tau q L (nPrev+1)*σ:=
    mul_nonneg (Scales.tau_pos q L (nPrev+1)).le hσ.1
  have hScalar:=prefix_arc_scalar hX hM htin hb
    (le_max_left (52:ℝ) (12*Cstar^2+4)) (le_max_right (52:ℝ) (12*Cstar^2+4))
    (show (0:ℝ)≤12*Cstar^2+4 by positivity)
  have hSub:=mul_le_mul_of_nonneg_right
    (add_le_add hBefore (le_refl
      ((256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3))*
        Scales.Gamma q L (nPrev+1)*(12*Cstar^2+4)*(Scales.d q L (nPrev+1))^2*
          (Scales.tau q L (nPrev+1)*σ))))
      (Real.exp_pos ((64*Scales.h L^Scales.beta q)*(Scales.tau q L (nPrev+1)*σ))).le
  apply le_trans hAfter
  apply le_trans hSub
  simpa only [time,mul_assoc,mul_left_comm,mul_comm] using hScalar

theorem exists_threshold {q K Cinit cGap δ hStar : ℝ} (hq : 3≤q)
    (hK : 16≤K) (hStar0 : 0<hStar) (hStarSmall : hStar<1/16)
    (hCinit : 1≤Cinit) (hcGap : 0<cGap) (hδ : 0<δ) (hδmax : δ≤1/64)
    {aOut:ℝ} (haOut:aOut<0) (uOut:ℝ→VortexState)
    (hOut:∀t∈Ioi aOut,uOut t∈Vortex.collisionFree ∧ HasDerivAt uOut (isolatedField (uOut t)) t)
    (hAOut:Intrinsic.A (uOut 0).1 (uOut 0).2=1)
    (hVOut:ActualSaddle.V (uOut 0).1 (uOut 0).2=0)
    (hCOut:0<Intrinsic.C (uOut 0).1 (uOut 0).2)
    (hROut:Intrinsic.R (uOut 0).1 (uOut 0).2=8*K^2) :
    ∃ ε>0,∃uRef:ℝ→VortexState,FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ε uRef ∧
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
    let Centry:=max 52 (12*Cstar^2+4)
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
    (‖Yc 0-R 0‖≤Cmatch*max (max |Aentry-1| (max |Uentry-hStar| |Ventry|)) ‖ξentry‖ ∧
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
      InheritedData q L n (μ n) tout CArc) ∧
    TriggeredEntryData q L δ Tplus Centry n N μ tin := by
  obtain ⟨ε,hε,uRef,hIncoming,Ta,hTa,hR,hUnique,Tplus,hTplus,b,hb,hbTa,hTaB,
    δarc,hδarc,cstar,hcstar,hcstarMax,Cstar,hCstar,hGeometry,
    η₀,hη₀,hη₀max,CArc,hCArc,Cmatch,hCmatch,entryTolerance,hEntry,
    Ctime,hCtime,Cstate,hCstate,qSection,hSection,hRotation,hSectionUnique,hOrbit,
    Larc,hLarc,hAll⟩ := FixedPositiveReferenceArcHelper.exists_threshold hq hK hStar0 hStarSmall
      hCinit hcGap hδ hδmax haOut uOut hOut hAOut hVOut hCOut hROut
  refine ⟨ε,hε,uRef,hIncoming,Ta,hTa,hR,hUnique,Tplus,hTplus,b,hb,hbTa,hTaB,
    δarc,hδarc,cstar,hcstar,hcstarMax,Cstar,hCstar,hGeometry,
    η₀,hη₀,hη₀max,CArc,hCArc,Cmatch,hCmatch,entryTolerance,hEntry,
    Ctime,hCtime,Cstate,hCstate,qSection,hSection,hRotation,hSectionUnique,hOrbit,
    Larc,hLarc,?_⟩
  intro L hLL
  have hAt:=hAll L hLL
  refine ⟨hAt.1,hAt.2.1,hAt.2.2.1,hAt.2.2.2.1,hAt.2.2.2.2.1,?_⟩
  intro T tin hT hT1 htin n N hnN hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial
    hInitial24 hInitialSupport hSame
  dsimp only
  intro Aentry Uentry Ventry θentry ξentry hp hξ hY hEntryClose
  have hOld:=hAt.2.2.2.2.2 hT hT1 htin hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial
    hInitial24 hInitialSupport hSame Aentry Uentry Ventry θentry ξentry hp hξ hY hEntryClose
  refine ⟨hOld,?_⟩
  obtain ⟨sout,hsout,hRadius,hSpeed,hUniqueOut,hTime,hState,hTail⟩:=hOld.2.2.2.2.2.2
  have hArc:=hTail.2.2.2.2.2.2.1
  have htin1:tin≤1:=by
    have hh:0≤Scales.tau q L n*Tplus:=mul_nonneg (Scales.tau_pos q L n).le
      ((hTa.trans hTplus).le)
    linarith
  exact @triggered_entry_at q L δ Tplus Cstar tin n N hq hAt.1 hAt.2.1 hδ hδmax
    htin htin1 hnN μ hArc

end EulerLean.Patch.TriggeredFixedArcEntryImpulseHelper
