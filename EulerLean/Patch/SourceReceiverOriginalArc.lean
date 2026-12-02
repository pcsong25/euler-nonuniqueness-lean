import EulerLean.Patch.SourceReceiverTransverseSection
import EulerLean.Patch.OriginalAbsoluteReceiverShape
import EulerLean.Patch.OriginalOrdinaryArcStages
import EulerLean.Patch.SelectedCurrentInheritedEntryC1

/-! All-index source arc continuation from genuine original crossing data.
Physical entry moments and coordinate closeness are derived, with the
original full age. The incoming reference is distinct from the given top
orbit. Tested future macro/pair geometry and its deadline stay explicit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceReceiverOriginalArc
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic CanonicalSpatialRescaling
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem exists_accuracy {q a Rout C cGap δ hStar θref B rn:ℝ} (hq:3≤q)
    (ha:a<0) (hC:1≤C) (hcGap:0<cGap) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hrnmax:rn≤1/16)
    (uRef:ℝ→VortexState) (hu:∀t∈Ioi a,HasDerivAt uRef (isolatedField (uRef t)) t)
    (hfree:∀t∈Ioi a,uRef t∈Vortex.collisionFree)
    (hA:Intrinsic.A (uRef 0).1 (uRef 0).2=1) (hV:ActualSaddle.V (uRef 0).1 (uRef 0).2=0)
    (hU:0<ActualSaddle.U (uRef 0).1 (uRef 0).2) (hCref:0<Intrinsic.C (uRef 0).1 (uRef 0).2)
    (hRout:Intrinsic.R (uRef 0).1 (uRef 0).2<Rout)
    (hStarBound:|hStar|≤1/16) (hu0:uRef 0=Reconstruction.fromSaddle 1 hStar 0 θref) :
    ∃ Ta>0,Intrinsic.R (uRef Ta).1 (uRef Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (uRef t).1 (uRef t).2=Rout →t=Ta) ∧
    ∃ Tplus>Ta,∃ b>0,b<Ta ∧Ta+b<Tplus ∧
    ∃ δarc>0,∃ cstar>0,cstar≤1/8 ∧∃ Cstar≥4,
      (∀ y:Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
        (fun z=>centralState (uRef z).1 (uRef z).2))≤2*δarc →
        (∀ i j:Fin 4,i≠j →2*cstar≤‖y i-y j‖) ∧∀ i j:Fin 4,‖y i-y j‖≤2*Cstar) ∧
    let r:=cstar/16
    let C0:=HierarchySourceArcDefectC1.allowance cstar Cstar Tplus
    ∃ η₀>(0:ℝ),η₀<1 ∧∃ CArc≥1,∃ Cmatch>0,∃ Ctime>0,∃ Cstate>0,
    ∀ accuracy>0,∀ᶠL:ℝ in atTop,
    ∀{ε η c Cfr sEnt tcur Scur ta:ℝ} (degrees:Finset ℕ),
    QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N:ℕ}{hq₀:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p:Parameters q L B N) (uOut:ℝ→VortexState)
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)),
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT→
    LowerMatchingData q L B N p uOut eQ eT→
    ∀(ψ:ℝ)(n:ℕ),n<N→0<ta→ta+tau q L n*Tplus≤1→
    let τ:=tau q L n
    let d:=d q L n
    let H:=ta+τ*Tplus
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z:=TransportedCanonicalReference.reference 1 (Ω 1)
    (∀t∈Icc (0:ℝ) H,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ z=>Z z+(R L k:Plane)) t≤δ*R L k)→
    (∀t∈Icc (0:ℝ) ta,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) ta,SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ 1 n)) t≤d*(rn/2))→
    (∀t∈Icc (0:ℝ) ta,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(Scales.a q L n)^2)→
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tcur Scur n Ω μ→tcur+τ*Scur=ta→
    unstable q L n (μ 1) ta-unstable q L n (μ 0) ta=hStar→
    (∀t∈Ioo ta H,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐx∂(volume:Measure Plane),μ 1 k l t x≠0→∀j∈Finset.univ.erase l,∀ᵐy∂(volume:Measure Plane),
        μ 1 k j t y≠0→cGap*Scales.d q L k≤‖x-y‖)→
    ∃Φ:ℝ→ℝ,
    (∀t∈Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),(Φ t,offset q L n (μ 1) t))) ∧
    InheritedData q L n (μ 1 n) ta C ∧
    let Aentry:=action q L n (μ 1) ta
    let Uentry:=unstable q L n (μ 1) ta
    let Ventry:=stable q L n (μ 1) ta
    let θentry:=Φ ta
    let ξentry:=offset q L n (μ 1) ta
    let ν:=SourceNormalizationExteriorC1.components ta τ d (μ 1 n)
    let un:=velocity ta τ d (fun t=>canonicalVelocity (Ω 1 t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
    let R:=SourceArcCenteredReference.reference (Circle.exp (θentry-θref)) uRef
    let ρ:=Scales.SourceArcErrorSmall.errorBound q L cstar Cstar (8*(CArc+C)) n
    let Δ:=(‖Yc 0-R 0‖+Tplus*ρ)*Real.exp ((3/cstar^2)*Tplus)
    ‖Yc 0-R 0‖≤Cmatch*max (max |Aentry-1| (max |Uentry-hStar| |Ventry|)) ‖ξentry‖ ∧
    Integrable (LiteralNormSourceSupport.budget r strength ν Vn 0)
      ((volume:Measure ℝ).restrict (Icc 0 Tplus)) ∧
    BddAbove (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) Tplus) ∧
    SourceRotationBudget.total Tplus r strength ν Vn 0<C0 ∧
    HierarchySourceArcConcentrationC1.Concentration (Scales.eta q L n) r CArc (ta/τ) Tplus ν un ∧
    (∀ s∈Icc (0:ℝ) Tplus,Metric.infDist (Yc s)
      (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (uRef z).1 (uRef z).2))≤δarc/2) ∧
    ∃ sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=Rout ∧
      (∃ g:ℝ,HasDerivAt (fun s=>SourceSectionRadius.radius (Yc s)) g sout ∧0<g) ∧
      (∀ s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Yc s)=Rout →s=sout) ∧
      |sout-Ta|≤Ctime*Δ ∧‖Yc sout-R Ta‖≤Cstate*Δ ∧
      |sout-Ta|≤accuracy ∧‖Yc sout-R Ta‖≤accuracy ∧
      let tout:=time ta τ sout
      let B:=fun t (j:Fin 4)=>centroid (μ 1 n j) t
      tout∈Ioo ta (ta+τ*Tplus) ∧ SourceSectionRadius.radius (B tout)=d^2*Rout ∧
      (∃ g:ℝ,HasDerivAt (fun t=>SourceSectionRadius.radius (B t)) g tout ∧0<g) ∧
      (∀ t∈Icc ta (ta+τ*(Ta+b)),SourceSectionRadius.radius (B t)=d^2*Rout →t=tout) ∧
      tout/τ=ta/τ+sout := by
  obtain ⟨Ta,hTa,hRefRoot,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,δarc,hδarc,
    cstar,hcstar,hcmax,Cstar,hCstar,hGeom,η₀,hη₀,hη01,CArc,hCArc,Cmatch,hCmatch,
    Ctime,hCtime,Cstate,hCstate,hFactory⟩:=
    SourceReceiverTransverseSection.exists_accuracy hq ha hC hcGap hδ hδmax uRef hu hfree
      hA hV hU hCref hRout hStarBound hu0
  refine ⟨Ta,hTa,hRefRoot,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,δarc,hδarc,
    cstar,hcstar,hcmax,Cstar,hCstar,hGeom,η₀,hη₀,hη01,CArc,hCArc,Cmatch,hCmatch,
    Ctime,hCtime,Cstate,hCstate,?_⟩
  intro accuracy hAccuracy
  obtain ⟨entryTolerance,hEntryTol,Larc,hLarc,hLater⟩:=hFactory accuracy hAccuracy
  filter_upwards [eventually_ge_atTop Larc,
    OriginalOrdinaryArcStages.eventually_entry_small hq hEntryTol B C] with L hL hSmall
  intro ε η c Cfr sEnt tcur Scur ta degrees hNum N hq₀ eQ p uOut eT hQuiet hTag hLower ψ n hn hta hEnd
  dsimp only
  intro hMacro hBox hCore hVar hCurrent hCurrentEnd hCross hSame
  let τ:=tau q L n
  let d:=Scales.d q L n
  let H:=ta+τ*Tplus
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
  let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Z:=TransportedCanonicalReference.reference 1 (Ω 1)
  have hτ:0<τ:=tau_pos q L n
  have hd:0<d:=Scales.d_pos q L n
  have hTp:0<Tplus:=hTa.trans hTaTp
  have htaH:ta≤H:=le_add_of_nonneg_right (mul_nonneg hτ.le hTp.le)
  have hta1:ta≤1:=htaH.trans hEnd
  let nf:Fin (N+1):=⟨n,Nat.lt_succ_of_lt hn⟩
  have hPreMacro:=fun t (ht:t∈Icc (0:ℝ) ta)=>hMacro t ⟨ht.1,ht.2.trans htaH⟩
  have hRows:=OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrnmax hC hta hta1
    degrees hNum hQuiet hTag hLower ψ nf hn hPreMacro hBox hCore hVar
  have hError:=((hRows.2.2 ta ⟨hta.le,le_rfl⟩ hStar hCross).trans
    (hSmall n ta ⟨hta.le,hta1⟩))
  obtain ⟨Φ,hΦ⟩:=SourceQuietChartPaths.exists_phase (axes q L n (μ 1)) (Icc (0:ℝ) ta) hBox
  have hCoordinate:=SourceQuietChartPaths.coordinates (hBox ta ⟨hta.le,le_rfl⟩)
  have hBoxEntry:(action q L n (μ 1) ta,unstable q L n (μ 1) ta,stable q L n (μ 1) ta)∈smallSaddleBox:=by
    have hA:|action q L n (μ 1) ta-1|≤1/16:=hCoordinate.2.2.1
    have hU:|unstable q L n (μ 1) ta|≤1/16:=hCoordinate.2.2.2.1
    have hV:|stable q L n (μ 1) ta|≤1/16:=hCoordinate.2.2.2.2.1
    refine ⟨?_,?_,?_⟩
    · constructor <;> linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2]
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hU
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hV
  have hChart:=fun t ht=>(hΦ t ht).2.2.2.2
  have hConfig:(fun i=>center (density d 1 (μ 1 n i ta))-
      SourceRigidResidual.mean (fun j=>center (density d 1 (μ 1 n j ta))))=
      CenteredGeometry.configuration (action q L n (μ 1) ta) (unstable q L n (μ 1) ta)
        (stable q L n (μ 1) ta) (Φ ta) (offset q L n (μ 1) ta) := by
    funext i
    have hi:=congrFun (OffsetErrors.configuration_reconstruction
      (fun j=>center (density d 1 (μ 1 n j ta)))) i
    change _+CenteredGeometry.points (axes q L n (μ 1) ta).2
      (axes q L n (μ 1) ta).1.1 (axes q L n (μ 1) ta).1.2 i=_ at hi
    rw [hChart ta ⟨hta.le,le_rfl⟩] at hi
    exact sub_eq_iff_eq_add.mpr (hi.symm.trans (add_comm _ _))
  obtain ⟨hFlow,hTransport,hOne,hTop,hPartition,hTr,hProps,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (uOut 0) hTag ψ
  have hIn:InheritedData q L n (μ 1 n) ta C:=
    (SelectedCurrentInheritedEntryHelper.selected_current_inherited_at hFlow (hTr n)
      (fun i=>(hProps n hn.le i).1) (fun i=>(hProps n hn.le i).2.1)
      (fun i=>(hProps n hn.le i).2.2.1) (fun i=>(hProps n hn.le i).2.2.2.1)
      hCurrent (hCurrentEnd.symm ▸ hta) (hCurrentEnd.symm ▸ hta1) ta
      (by rw [hCurrentEnd];exact ⟨hta.le,le_rfl⟩)).2
  have hCar:=OriginalReceiverStoppedHistory.triggered_carrier hδ.le hEnd p (uOut 0) hTag ψ hMacro
  have hAt {t:ℝ}(ht:t∈Icc ta H):t∈Icc (0:ℝ) 1:=⟨hta.le.trans ht.1,ht.2.trans hEnd⟩
  have hCenters (t:ℝ)(ht:t∈Icc ta H)(i:Fin 4):centers (μ 1 n) i t∈
      Metric.closedBall (Z t+(R L n:Plane)) (δ*R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hFlow.inverse_at t (hAt ht))
      (hTr n i t (hAt ht)) (memLp_one_iff_integrable.mp (hProps n hn.le i).1) (hProps n hn.le i).2.2.1
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr n i) (hProps n hn.le i).1 t (hAt ht)).1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr n i) (hProps n hn.le i).2.1 t (hAt ht)).1
      hp.2.1 (hp.2.2.trans (hProps n hn.le i).2.2.2.1)
      (mul_nonneg hδ.le (R_pos L n).le) (hCar t ⟨hta.le.trans ht.1,ht.2⟩ n hn.le i)).2.2
  have hZ:ContinuousOn Z (Icc ta H):=
    (TransportedCanonicalReference.bounds (M:=(eLpNorm _ 1 volume).toReal+
      (eLpNorm _ (ENNReal.ofReal q) volume).toReal) zero_lt_one (by linarith only [hq])
      hFlow hTransport hOne hTop le_rfl).1.continuous.continuousOn
  let b0:=fun i=>TriggeredHierarchyInitialData.centers q L B p (uOut 0) ψ (nf,i)
  have hDisk (i:Fin 4):μ₀ n i=ᵐ[volume] fun x=>DiskDensity.density (Scales.a q L n) (x-b0 i):=by
    apply Eventually.of_forall
    intro x
    simp only [μ₀,TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hn.le,
      TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,
      TranslatedDiskLp.density,b0,nf,sub_eq_add_neg]
  have hInit (i:Fin 4):
      variance (μ 1 n i ta)+d^2*deficit (Scales.a q L n) (μ 1 n i ta)≤C*(Scales.a q L n)^2 ∧
      (∫x:Plane,μ 1 n i ta x*‖x-center (μ 1 n i ta)‖^24)≤C*d^24*(eta q L n*(1+ta/τ))^8 ∧
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ 1 n i ta))
        (d*(C*SupportScale.polynomialRadius (eta q L n) (ta/τ)))→μ 1 n i ta x=0):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hE,hM,hS⟩:=hIn i
    exact ⟨hE,hM,hS⟩
  have hLaterL:=hLater L hL
  have hResult:=hLaterL.2.2.2.2.2 zero_lt_one le_rfl hta.le hn.le hEnd
    hFlow hTransport hOne hTop (μ 1) μ₀ (fun k hk=>hTr k) (Eventually.of_forall fun x=>congrFun hPartition x)
    (fun k hk i=>(hProps k hk i).1) (fun k hk i=>(hProps k hk i).2.1)
    (fun k hk i=>(hProps k hk i).2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.1)
    (fun k hk i=>(hProps k hk i).2.2.2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.2.2)
    Z hZ (fun t ht=>hCar t ⟨hta.le.trans ht.1,ht.2⟩) hCenters b0 hDisk
    (fun i=>(hInit i).1) (fun i=>(hInit i).2.1) (fun i=>(hInit i).2.2) hSame
    (action q L n (μ 1) ta) (unstable q L n (μ 1) ta) (stable q L n (μ 1) ta) (Φ ta)
    (offset q L n (μ 1) ta) hBoxEntry hCoordinate.2.2.2.2.2.1
    (by simpa only [SourceNormalizationExteriorC1.components,time,mul_zero,add_zero,
      ClusterCorrectedTransport.centers,TransportMoment.centroid,CorrectedEnergyStatic.center] using hConfig) hError
  exact ⟨Φ,hChart,hIn,hResult⟩

end EulerLean.Patch.SourceReceiverOriginalArc
