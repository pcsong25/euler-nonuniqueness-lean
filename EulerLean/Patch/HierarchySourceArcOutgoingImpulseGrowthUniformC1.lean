import EulerLean.Patch.HierarchySourceArcOutgoingEntryMatchingUniformC1
import EulerLean.Patch.HierarchyBoundedClusterImpulseRateC1
import EulerLean.Patch.HierarchySourceArcImpulseGrowthUniformC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1

/-!
# Impulse growth on the SAME uniformly selected outgoing-entry arc

Printed35--36,43--44. ONE uniform entry-matching witness retains its entire
constants, threshold, original histories, SAME qSection and selected sout.
The actual concentration/tube derives physical diameter and d-cores after
BOTH genuine first moments. The actual bounded-cluster rate and original
physical-zero FTC give growth from the literal entry impulse.
Only the registered arc-growth Data is reused as an OUTPUT: no independent
arc factory, constant identification, zero-entry premise, phase reset,
new ordinary hypothesis, threshold or selected scale is introduced.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcOutgoingImpulseGrowthUniformC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 MaterialStreamHessian Vortex ConfigurationField
open HierarchySourceArcImpulseGrowthUniformC1
open scoped ENNReal Topology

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
      ∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) Tplus,
        ArcStageGrowthData q L nPrev μ tin σ Cstar :=by
  obtain ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η0,hη0,hη01,Ca,hCa,Cm,hCm,entryTol,hTol,
    Ctime,hCtime,Cstate,hCstate,qSection,hQcoeff,hQrotate,hQunique,hQorbit,Larc,hLarc,hAll⟩:=
    HierarchySourceArcOutgoingEntryMatchingUniformC1.exists_threshold hq ha hCinit hcGap hδ hδmax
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
    hMomOut,hAnchor,hMean,hAge,hErrorBounds,hLastE⟩:=
    hGiven hT hT1 htin hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop
      hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport
      hSame Aentry Uentry Ventry θentry ξentry hBox hξ hEntry hError
  refine ⟨hMatch,hBI,hBB,hBudget,hCon,hTube,sout,hsout,hRadius,hTransverse,hUnique,hTimeError,hStateError,
    hMomOut,hAnchor,hMean,hAge,hErrorBounds,hLastE,?_⟩
  intro nPrev hn
  subst n
  let d:=Scales.d q L (nPrev+1)
  let τ:=Scales.tau q L (nPrev+1)
  let Γ:=Scales.Gamma q L (nPrev+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (nPrev+1))
  let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N (nPrev+1) strength (fun j i=>μ j i t)
  let I:=TransportMoment.centroid ω
  let R:=centroidRate ω F
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  let M:=64*Scales.h L^Scales.beta q
  let F0:=H*Γ*(12*Cs^2+4)*d^2
  let U:=τ*Tplus
  let D:=fun v:ℝ=>‖I (tin+v)‖
  let Rshift:=fun v:ℝ=>R (tin+v)
  let f:=fun _:ℝ=>F0
  have hd:0<d:=Scales.d_pos q L (nPrev+1)
  have hτ:0<τ:=Scales.tau_pos q L (nPrev+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (nPrev+1)
  have hTp:0<Tplus:=hTa.trans hTaTp
  have hU:0≤U:=mul_nonneg hτ.le hTp.le
  have hM:0≤M:=mul_nonneg (by norm_num : (0:ℝ)≤64)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hH:0≤H:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    (Real.rpow_pos_of_pos (Scales.R_pos L nPrev) _).le
  have hF0:0≤F0:=mul_nonneg
    (mul_nonneg (mul_nonneg hH hΓ.le) (by positivity)) (sq_nonneg d)
  have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) U):tin+v∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin hv.1,(add_le_add le_rfl hv.2).trans hEnd⟩
  have hTimeOpen (v:ℝ) (hv:v∈Ioo (0:ℝ) U):tin+v∈Ioo (0:ℝ) T:=
    ⟨add_pos_of_nonneg_of_pos htin hv.1,(add_lt_add_of_le_of_lt (le_refl tin) hv.2).trans_le hEnd⟩
  have hTin:tin∈Icc (0:ℝ) T:=by simpa only [add_zero] using hTime 0 ⟨le_rfl,hU⟩
  obtain ⟨hField,hAC,hC1,hRC,hRI,hCurrent,hJet,hFTC⟩:=
    HierarchySignedImpulseDynamicsC1.at_index hT hnN hflow hΩtr hΩ1 hΩTop
      μ μ0 htr hInit h1 hTop (hCS (nPrev+1) hnN) (hμ (nPrev+1) hnN)
  change (∀t∈Ioo (0:ℝ) T,HasDerivAt I (R t) t) at hJet
  change (∀t∈Icc (0:ℝ) T,I t=I 0+∫v in 0..t,R v) at hFTC
  have hIC:ContinuousOn I (Icc (0:ℝ) T):=hAC.continuousOn.mono Icc_subset_uIcc
  have hShift:ContinuousOn (fun v:ℝ=>tin+v) (Icc (0:ℝ) U):=by fun_prop
  have hDC:ContinuousOn D (Icc (0:ℝ) U):=(hIC.comp hShift hTime).norm
  have hRSC:ContinuousOn Rshift (Icc (0:ℝ) U):=hRC.comp hShift hTime
  have hDI:IntervalIntegrable D volume 0 U:=hDC.intervalIntegrable_of_Icc hU
  have hRSI:IntervalIntegrable Rshift volume 0 U:=hRSC.intervalIntegrable_of_Icc hU
  have hfC:Continuous f:=by dsimp only [f]; fun_prop
  have hfI:IntervalIntegrable f volume 0 U:=hfC.intervalIntegrable 0 U
  have hMajorI:IntervalIntegrable (fun v=>M*D v+f v) volume 0 U:=
    (hDI.const_mul M).add hfI
  have hf0:∀ᵐv∂((volume:Measure ℝ).restrict (Icc 0 U)),0≤f v:=
    Eventually.of_forall (fun _=>hF0)
  have hRate (v:ℝ) (hv:v∈Ioo (0:ℝ) U):‖Rshift v‖≤M*D v+f v:=by
    have hNative:v/τ∈Icc (0:ℝ) Tplus:=⟨div_nonneg hv.1.le hτ.le,
      (div_le_iff₀ hτ).mpr (by simpa only [U,mul_comm] using hv.2.le)⟩
    have hTimeEq:time tin τ (v/τ)=tin+v:=by dsimp only [time];field_simp
    have ht:=hTimeOpen v hv
    have htC:=Ioo_subset_Icc_self ht
    have htStage:tin+v∈Icc tin (tin+τ*Tplus):=
      ⟨le_add_of_nonneg_right hv.1.le,add_le_add le_rfl hv.2.le⟩
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ (nPrev+1))
    let bnow:=fun i=>center (μ (nPrev+1) i (tin+v))
    let ynow:=fun i=>center (ν i (v/τ))
    let Ynow:=fun i=>ynow i-SourceRigidResidual.mean ynow
    have hNowTop (i:Fin 4):MemLp (μ (nPrev+1) i (tin+v)) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
        (htr (nPrev+1) hnN i) (hTop (nPrev+1) hnN i) (tin+v) htC).1
    have hMom (i:Fin 4):=SourceCenteredCarrierScalingC1.properties (r:=(1:ℝ)) hd
      (hNowTop i) (hcarrier (tin+v) htStage (nPrev+1) hnN i)
    have hY (i:Fin 4):ynow i=d⁻¹ • bnow i:=by
      simpa only [ynow,ν,SourceNormalizationExteriorC1.components,hTimeEq,bnow] using (hMom i).2.2.1
    have hPhysical (i:Fin 4):bnow i=d • ynow i:=by
      rw [hY,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    have hGeometry:=hGeom Ynow ((hTube (v/τ) hNative).trans (by linarith only [hδa]))
    have hDiff (i j:Fin 4):Ynow i-Ynow j=ynow i-ynow j:=by
      dsimp only [Ynow]
      rw [sub_sub_sub_comm,sub_self,sub_zero]
    have hDiam (i j:Fin 4):‖bnow i-bnow j‖≤2*Cs*d:=by
      rw [hPhysical,hPhysical,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
      have hh:=hGeometry.2 i j
      rw [hDiff] at hh
      exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq (by ring)
    have hrUnit:c/16≤(1:ℝ):=by linarith only [hcmax]
    have hCore (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (bnow i) d→
        μ (nPrev+1) i (tin+v) x=0:=by
      have hCi:=hCon.1 (v/τ) hNative i
      have hRadiusLe:=((hCi.2.2.2.2.2.2.2.1).trans_lt hCi.2.2.2.2.2.2.2.2).le.trans hrUnit
      have hN:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (ν i (v/τ))) (1:ℝ)→
          ν i (v/τ) x=0:=by
        filter_upwards [hCi.2.2.2.2.2.2.1] with x hx
        exact fun hn=>hx (fun hm=>hn (Metric.closedBall_subset_closedBall hRadiusLe hm))
      have hN0:∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (center (CanonicalSpatialRescaling.density d 1 (μ (nPrev+1) i (tin+v)))) (1:ℝ)→
          CanonicalSpatialRescaling.density d 1 (μ (nPrev+1) i (tin+v)) x=0:=by
        simpa only [ν,SourceNormalizationExteriorC1.components,hTimeEq] using hN
      simpa only [mul_one] using (hMom i).2.2.2.mpr hN0
    have hData:=HierarchyBoundedClusterImpulseRateC1.at_time hT hq hL hScale hδ hδmax hnN
      hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass
      (hCS (nPrev+1) hnN) (hμ (nPrev+1) hnN) (tin+v) ht (Z (tin+v))
      (hcarrier (tin+v) htStage) Cs (by linarith only [hCs]) hDiam hCore
    obtain ⟨_,_,_,_,_,_,_,_,hh⟩:=hData
    change ‖deriv I (tin+v)‖≤M*‖I (tin+v)‖+F0 at hh
    change ‖deriv I (tin+v)‖≤M*D v+f v at hh
    rw [(hJet (tin+v) ht).deriv] at hh
    exact hh
  have hRateAE:∀ᵐv∂((volume:Measure ℝ).restrict (Ioo 0 U)),‖Rshift v‖≤M*D v+f v:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun v hv=>hRate v hv)
  have hRateClosed:∀ᵐv∂((volume:Measure ℝ).restrict (Icc 0 U)),‖Rshift v‖≤M*D v+f v:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hRateAE
  have hRIT:IntervalIntegrable R volume 0 T:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hRI
  have hR0tin:IntervalIntegrable R volume 0 tin:=hRIT.mono_set (by
    simpa only [uIcc_of_le hTin.1,uIcc_of_le hT.le] using Icc_subset_Icc le_rfl hTin.2)
  have hStageFTC (v:ℝ) (hv:v∈Icc (0:ℝ) U):I (tin+v)=I tin+∫w in 0..v,Rshift w:=by
    have hR0time:IntervalIntegrable R volume 0 (tin+v):=hRIT.mono_set (by
      simpa only [uIcc_of_le (hTime v hv).1,uIcc_of_le hT.le] using
        Icc_subset_Icc le_rfl (hTime v hv).2)
    have hSub:I (tin+v)-I tin=∫w in tin..tin+v,R w:=by
      rw [hFTC (tin+v) (hTime v hv),hFTC tin hTin]
      simpa only [add_sub_add_left_eq_sub] using
        intervalIntegral.integral_interval_sub_left hR0time hR0tin
    have hTranslation:(∫w in 0..v,Rshift w)=∫w in tin..tin+v,R w:=by
      simpa only [Rshift,add_zero] using
        intervalIntegral.integral_comp_add_left (f:=R) (a:=0) (b:=v) tin
    rw [←hTranslation] at hSub
    exact (sub_eq_iff_eq_add.mp hSub).trans (add_comm _ _)
  have hIntegral (v:ℝ) (hv:v∈Icc (0:ℝ) U):D v≤D 0+∫w in 0..v,M*D w+f w:=by
    have hSub:uIcc (0:ℝ) v⊆uIcc 0 U:=by
      simpa only [uIcc_of_le hv.1,uIcc_of_le hU] using Icc_subset_Icc le_rfl hv.2
    have hNormI:IntervalIntegrable (fun w=>‖Rshift w‖) volume 0 v:=(hRSI.mono_set hSub).norm
    have hDomI:IntervalIntegrable (fun w=>M*D w+f w) volume 0 v:=hMajorI.mono_set hSub
    have hCompare:=intervalIntegral.integral_mono_ae_restrict hv.1 hNormI hDomI
      (hRateClosed.filter_mono (ae_mono
        (Measure.restrict_mono (Icc_subset_Icc le_rfl hv.2) le_rfl)))
    calc
      D v=‖I tin+∫w in 0..v,Rshift w‖:=congrArg norm (hStageFTC v hv)
      _≤‖I tin‖+‖∫w in 0..v,Rshift w‖:=norm_add_le _ _
      _≤‖I tin‖+∫w in 0..v,‖Rshift w‖:=add_le_add le_rfl
        (intervalIntegral.norm_integral_le_integral_norm hv.1)
      _≤D 0+∫w in 0..v,M*D w+f w:=by simpa only [D,add_zero] using add_le_add le_rfl hCompare
  have hStageGrowth:=ContinuousIntegratedGronwall.bound hU hM hDC hfI hf0 hIntegral
  intro σ hσ
  have hElapsed:τ*σ∈Icc (0:ℝ) U:=⟨mul_nonneg hτ.le hσ.1,mul_le_mul_of_nonneg_left hσ.2 hτ.le⟩
  have hh:=hStageGrowth (τ*σ) hElapsed
  simpa only [D,add_zero,f,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_comm (τ*σ) F0,ArcStageGrowthData,time] using hh

end EulerLean.Patch.HierarchySourceArcOutgoingImpulseGrowthUniformC1
