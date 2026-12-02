import EulerLean.Patch.HierarchySourceArcCrossingUniformC1
import EulerLean.Patch.SourceOutgoingEntryMatchingC1
import EulerLean.Vortex.SourceOutgoingSectionOrbit

/-!
# Actual arc crossing matched to the same fixed outgoing reference

Source PDF23,41,60--61. ONE uniform arc factory retains all constants,
thresholds and the same actual crossing. The incoming section invariants
and true isolated uniqueness derive the fixed outgoing comparison rotation
before all scales and histories. Original weighted first moments, exact
new-zero density and genuine exterior mean anchor yield the summed error
factors4/2, with the full preceding physical age unchanged.

No orbit, physical phase or large scale is chosen again. Entry chart/history
hypotheses remain ordinary; matching is bounded by the actual Delta and is
not asserted to have order eta squared. No future outgoing stage is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcOutgoingEntryMatchingUniformC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 Vortex ConfigurationField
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
      ∀E:ℝ,max (η^2) (4*(Cstate*Δ))≤E→η^2≤E ∧Ev0≤E ∧Em0≤E := by
  obtain ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cg,hCg,hGeom,η₀,hη₀,hη₀1,Ca,hCa,Cm,hCm,entryTol,hTol,
    Ctime,hCtime,Cstate,hCstate,Larc,hLarc,hAll⟩:=
    HierarchySourceArcCrossingUniformC1.exists_threshold hq ha hCinit hcGap hδ hδmax
      u hu hfree hA hV hU hC hRout hStarBound hu0
  have hBranch:=BranchInvariant.positive_branch_state isOpen_Ioi isPreconnected_Ioi ha
    hu hfree hA hV hU hC
  have hTaBranch:=hBranch Ta (ha.trans hTa)
  obtain ⟨qSection,hqSection,hSection,hSectionUnique,hOrbit⟩:=
    SourceOutgoingSectionOrbit.exists_shift_rotation haOut ha hTa.le uOut u hOut
      (fun t ht=>⟨hfree t ht,hu t ht⟩) hTaBranch.1 hAOut hTaBranch.2.1 hVOut
      hTaBranch.2.2.2.2.1 hCOut (hRefCross.trans hROut.symm)
  refine ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cg,hCg,hGeom,η₀,hη₀,hη₀1,Ca,hCa,Cm,hCm,entryTol,hTol,
    Ctime,hCtime,Cstate,hCstate,qSection,hqSection,hSection,hSectionUnique,hOrbit,Larc,hLarc,?_⟩
  intro L hLate
  obtain ⟨hL,hScale,hMargins,hEtaAll,hMargin,hHistory⟩:=hAll L hLate
  refine ⟨hL,hScale,hMargins,hEtaAll,hMargin,?_⟩
  intro T tin hT hT1 htin n N hnN hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTp:0<Tplus:=hTa.trans hTaTp
  intro Ae Ue Ve θe ξe hBox hξ hEntry hError
  let qEntry:=Circle.exp (θe-θref)
  let R:=SourceArcCenteredReference.reference qEntry u
  let ρ:=Scales.SourceArcErrorSmall.errorBound q L c Cg (8*(Ca+Cinit)) n
  let Δ:=(‖Yc 0-R 0‖+Tplus*ρ)*Real.exp ((3/c^2)*Tplus)
  obtain ⟨hMatch,hBI,hBdd,hTotal,hCon,hTube,sout,hsout,hRoot,hRootJet,hRootUnique,hTime,hState⟩:=
    hHistory hT hT1 htin hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ₀
      htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
      Ae Ue Ve θe ξe hBox hξ hEntry hError
  have hsoutClosed:sout∈Icc (0:ℝ) Tplus:=
    ⟨(sub_pos.mpr hbTa).le.trans hsout.1.le,hsout.2.le.trans hRight.le⟩
  let tout:=time tin τ sout
  let νout:=SourceNormalizationExteriorC1.components tout τ d (μ n)
  let yin:Configuration:=fun i=>centroid (ν i) sout
  let yout:Configuration:=fun i=>centroid (νout i) 0
  let cout:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tout
  let qOut:Circle:=qEntry*qSection
  let zout:=SourceArcCenteredReference.reference qOut uOut 0
  obtain ⟨hMom,hAnchor,hMean,hAge,hConvert⟩:=SourceOutgoingEntryMatchingC1.entry_at_time
    hT hd hτ hTp.le htin hEnd hsoutClosed hflow hΩtr hΩ1 hΩTop
    (Scales.Gamma q L n) (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) (hCS n hnN) (hμ n hnN)
  have hReference:SourceArcCenteredReference.reference qEntry u Ta=zout:=
    SourceOutgoingSectionOrbit.reference_at_section hSection qEntry
  have hClose:‖(fun i=>yin i-SourceRigidResidual.mean yin)-zout‖≤Cstate*Δ:=by
    have hh:‖Yc sout-SourceArcCenteredReference.reference qEntry u Ta‖≤Cstate*Δ:=hState
    rw [hReference] at hh
    exact hh
  have hBounds:=hConvert zout (Cstate*Δ) hClose
  refine ⟨hMatch,hBI,hBdd,hTotal,hCon,hTube,sout,hsout,hRoot,hRootJet,hRootUnique,hTime,hState,
    hMom,hAnchor,hMean,hAge,hBounds,?_⟩
  intro E hE
  have hEtaE:η^2≤E:=(le_max_left _ _).trans hE
  have hErrorE:4*(Cstate*Δ)≤E:=(le_max_right _ _).trans hE
  exact ⟨hEtaE,hBounds.2.1.trans hErrorE,hBounds.2.2.trans
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤4) hBounds.1).trans hErrorE)⟩

end EulerLean.Patch.HierarchySourceArcOutgoingEntryMatchingUniformC1
