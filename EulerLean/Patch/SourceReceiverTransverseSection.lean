import EulerLean.Patch.HierarchySourceArcCrossingUniformC1
import EulerLean.Patch.SourcePhysicalSectionRadius

/-! Source Lemma5.8: same original finite Euler tags, every n<=N including0.
The actual primitive continuation/crossing proof is reused; original entry age,
physical radius/derivative and same phase remain literal. Arc constants precede
accuracy; smaller true entry error plus one all-later scale pays both endpoint
errors. Background tested-horizon geometry and primitive transport remain input;
no FullArcData, desired crossing, renewed disk or retuned phase is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceReceiverTransverseSection
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 Vortex ConfigurationField
open scoped ENNReal Topology

theorem exists_accuracy {q a Rout Cinit cGap δ hStar θref : ℝ} (hq : 3≤q)
    (ha : a<0) (hCinit : 1≤Cinit) (hcGap : 0<cGap) (hδ : 0<δ) (hδmax : δ≤1/64)
    (u : ℝ→VortexState) (hu : ∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2=1) (hV : ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU : 0<ActualSaddle.U (u 0).1 (u 0).2) (hC : 0<Intrinsic.C (u 0).1 (u 0).2)
    (hRout : Intrinsic.R (u 0).1 (u 0).2<Rout)
    (hStarBound : |hStar|≤1/16) (hu0 : u 0=Reconstruction.fromSaddle 1 hStar 0 θref) :
    ∃ Ta>0,Intrinsic.R (u Ta).1 (u Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (u t).1 (u t).2=Rout →t=Ta) ∧
    ∃ Tplus>Ta,∃ b>0,b<Ta ∧Ta+b<Tplus ∧
    ∃ δarc>0,∃ cstar>0,cstar≤1/8 ∧∃ Cstar≥4,
      (∀ y:Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
        (fun z=>centralState (u z).1 (u z).2))≤2*δarc →
        (∀ i j:Fin 4,i≠j →2*cstar≤‖y i-y j‖) ∧∀ i j:Fin 4,‖y i-y j‖≤2*Cstar) ∧
    let r:=cstar/16
    let C0:=HierarchySourceArcDefectC1.allowance cstar Cstar Tplus
    ∃ η₀>0,η₀<1 ∧∃ CArc≥1,∃ Cmatch>0,∃ Ctime>0,∃ Cstate>0,
    ∀ accuracy>0,∃ entryTolerance>0,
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
      |sout-Ta|≤accuracy ∧‖Yc sout-R Ta‖≤accuracy ∧
      let tout:=time tin τ sout
      let B:=fun t (j:Fin 4)=>centroid (μ n j) t
      tout∈Ioo tin (tin+τ*Tplus) ∧ SourceSectionRadius.radius (B tout)=d^2*Rout ∧
      (∃ g:ℝ,HasDerivAt (fun t=>SourceSectionRadius.radius (B t)) g tout ∧0<g) ∧
      (∀ t∈Icc tin (tin+τ*(Ta+b)),SourceSectionRadius.radius (B t)=d^2*Rout →t=tout) ∧
      tout/τ=tin/τ+sout := by
  obtain ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,Cm,hCm,ein,hein,
    Ctime,hCtime,Cstate,hCstate,Lb,hLb,hBase⟩ :=
    HierarchySourceArcCrossingUniformC1.exists_threshold hq ha hCinit hcGap hδ hδmax
      u hu hfree hA hV hU hC hRout hStarBound hu0
  refine ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,Cm,hCm,
    Ctime,hCtime,Cstate,hCstate,?_⟩
  intro accuracy hAccuracy
  let ex := Real.exp ((3/c^2)*Tplus)
  let Cpay := 1+Ctime+Cstate
  let w := accuracy/(2*Cpay*ex)
  let entryTolerance := min ein (w/Cm)
  have hex : 0<ex := Real.exp_pos _
  have hPay : 0<Cpay := by dsimp only [Cpay];linarith only [hCtime,hCstate]
  have hw : 0<w := div_pos hAccuracy (by positivity)
  have hEntryTolerance : 0<entryTolerance := lt_min hein (div_pos hw hCm)
  have hTp : 0<Tplus := hTa.trans hTaTp
  have hRhoTarget : 0<w/(1+Tplus) := div_pos hw (by linarith only [hTp])
  obtain ⟨Larc,hLower,hLarc,hRho⟩ := Scales.SourceArcErrorSmall.exists_threshold hq hc
    (by linarith only [hCs]) (by linarith only [hCa,hCinit] : 0≤8*(Ca+Cinit)) hRhoTarget Lb
  refine ⟨entryTolerance,hEntryTolerance,Larc,hLarc,?_⟩
  intro L hLate
  obtain ⟨hL,hScale,hMargins,hEtaAll,hMargin,hHistory⟩ := hBase L (hLower.trans hLate)
  refine ⟨hL,hScale,hMargins,hEtaAll,hMargin,?_⟩
  intro T tin hT hT1 htin n N hnN hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
  let B:=fun t (j:Fin 4)=>centroid (μ n j) t
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  intro Ae Ue Ve θe ξe hBox hξ hEntry hError
  obtain ⟨hMatch,hBI,hBdd,hTotal,hCon,hTube,sout,hsout,hRoot,hJet,hUnique,hTime,hState⟩ :=
    hHistory hT hT1 htin hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
      hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
      Ae Ue Ve θe ξe hBox hξ hEntry (hError.trans (min_le_left _ _))
  let R:=SourceArcCenteredReference.reference (Circle.exp (θe-θref)) u
  let ρ:=Scales.SourceArcErrorSmall.errorBound q L c Cs (8*(Ca+Cinit)) n
  let Δ:=(‖Yc 0-R 0‖+Tplus*ρ)*ex
  have hρ : 0≤ρ := by
    have hh := Scales.h_pos L
    have hCs0 : 0≤Cs := by linarith only [hCs]
    have hVar0 : 0≤8*(Ca+Cinit) := by linarith only [hCa,hCinit]
    dsimp only [ρ,Scales.SourceArcErrorSmall.errorBound]
    positivity
  have hMatchSmall : ‖Yc 0-R 0‖≤w := by
    have he := mul_le_mul_of_nonneg_left (hError.trans (min_le_right _ _)) hCm.le
    have hcanc : Cm*(w/Cm)=w := by field_simp
    exact hMatch.trans (he.trans_eq hcanc)
  have hTpRho : Tplus*ρ≤w := by
    have hr : ρ≤w/(1+Tplus) := (hRho L hLate n).le
    have hm := (le_div_iff₀ (show 0<1+Tplus by linarith only [hTp])).mp hr
    nlinarith only [hm,hρ]
  have hΔ0 : 0≤Δ := mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hTp.le hρ)) hex.le
  have hΔPaid : Δ≤accuracy/Cpay := by
    have hh := mul_le_mul_of_nonneg_right (add_le_add hMatchSmall hTpRho) hex.le
    have he : (w+w)*ex=accuracy/Cpay := by dsimp only [w];field_simp;ring
    exact hh.trans_eq he
  have hTimePaid : |sout-Ta|≤accuracy := by
    have hh : Ctime*Δ≤Cpay*Δ := mul_le_mul_of_nonneg_right (by dsimp only [Cpay];linarith only [hCstate]) hΔ0
    have hp := mul_le_mul_of_nonneg_left hΔPaid hPay.le
    have he : Cpay*(accuracy/Cpay)=accuracy := by field_simp
    exact hTime.trans (hh.trans (hp.trans_eq he))
  have hStatePaid : ‖Yc sout-R Ta‖≤accuracy := by
    have hh : Cstate*Δ≤Cpay*Δ := mul_le_mul_of_nonneg_right (by dsimp only [Cpay];linarith only [hCtime]) hΔ0
    have hp := mul_le_mul_of_nonneg_left hΔPaid hPay.le
    have he : Cpay*(accuracy/Cpay)=accuracy := by field_simp
    exact hState.trans (hh.trans (hp.trans_eq he))
  have hPhysical:=SourcePhysicalSectionRadius.properties hT hd hτ hTp.le htin hEnd hflow hΩtr hΩ1 hΩTop
    (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) (hCS n hnN) (hμ n hnN)
  change (∀ s∈Icc (0:ℝ) Tplus,SourceSectionRadius.radius (Yc s)=
      (d^2)⁻¹*SourceSectionRadius.radius (B (time tin τ s)) ∧
      ∀ R:ℝ,SourceSectionRadius.radius (Yc s)=R ↔
        SourceSectionRadius.radius (B (time tin τ s))=d^2*R) ∧
    ∀ s∈Ioo (0:ℝ) Tplus,∀ v:ℝ,HasDerivAt (fun z=>SourceSectionRadius.radius (Yc z)) v s →
      HasDerivAt (fun t=>SourceSectionRadius.radius (B t)) ((d^2/τ)*v) (time tin τ s) at hPhysical
  have hs0:0<sout:=(sub_pos.mpr hbTa).trans hsout.1
  have hsTp:sout<Tplus:=hsout.2.trans hRight
  let tout:=time tin τ sout
  have htout:tout∈Ioo tin (tin+τ*Tplus):=by
    dsimp only [tout,time]
    constructor <;> nlinarith only [mul_pos hτ hs0,mul_lt_mul_of_pos_left hsTp hτ]
  have hPhysRoot:SourceSectionRadius.radius (B tout)=d^2*Rout:=
    ((hPhysical.1 sout ⟨hs0.le,hsTp.le⟩).2 Rout).mp hRoot
  obtain ⟨g,hg,hgpos⟩:=hJet
  have hPhysJet:=hPhysical.2 sout ⟨hs0,hsTp⟩ g hg
  have hPhysPos:0<(d^2/τ)*g:=mul_pos (div_pos (pow_pos hd _) hτ) hgpos
  refine ⟨hMatch,hBI,hBdd,hTotal,hCon,hTube,sout,hsout,hRoot,⟨g,hg,hgpos⟩,hUnique,hTime,hState,
    hTimePaid,hStatePaid,htout,hPhysRoot,⟨_,hPhysJet,hPhysPos⟩,?_,?_⟩
  · intro t ht htR
    let s:ℝ:=(t-tin)/τ
    have hs:Icc (0:ℝ) (Ta+b) s:=by
      constructor
      · exact div_nonneg (sub_nonneg.mpr ht.1) hτ.le
      · apply (div_le_iff₀ hτ).mpr
        nlinarith only [ht.2]
    have hsFull:s∈Icc (0:ℝ) Tplus:=⟨hs.1,hs.2.trans hRight.le⟩
    have hBack:time tin τ s=t:=by
      dsimp only [s,time]
      rw [mul_div_cancel₀ _ hτ.ne']
      ring
    have hsRoot:SourceSectionRadius.radius (Yc s)=Rout:=
      ((hPhysical.1 s hsFull).2 Rout).mpr (by rwa [hBack])
    have he:s=sout:=hUnique s hs hsRoot
    calc t=time tin τ s:=hBack.symm
         _=tout:=by rw [he]
  · dsimp only [tout,time]
    rw [add_div,mul_div_cancel_left₀ sout hτ.ne']

end EulerLean.Patch.SourceReceiverTransverseSection
