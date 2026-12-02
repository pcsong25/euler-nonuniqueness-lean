import EulerLean.Patch.HierarchyQuietSelectedGlobalPhaseC1
import EulerLean.Patch.HierarchySourceGlobalPhaseResidualC1

/-! Zero-anchored actual global residuals on the SAME selected quiet0/triggered1
families. ONE universal residual capability FIRST, ONE initial-comparison
selector LAST; original physical-zero age and every old selected output remain. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedGlobalPhaseResidualC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily CorrectedEnergyStatic
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open HierarchyQuietSelectedGlobalPhaseC1
open scoped ENNReal Topology


/-- OUTPUT only: the ENTIRE actual residual packet with zero INSIDE its SAME lift witness. -/
def ZeroAnchoredGlobalPhaseResidualData (q L δ tin S C Cres : ℝ) (n N : ℕ)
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
    Φ 0=0 ∧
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
    ∀s∈Ioo (-s0) S,∀Z:Plane,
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
      |HierarchySourcePhaseResidualC1.patch p e|≤Cres*E

private theorem zero_anchor {q L δ tin S C Cres:ℝ} {n N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hg:HierarchySourceGlobalPhaseResidualC1.GlobalPhaseResidualData q L δ tin S C Cres n N Ω μ)
    (h0:let a:=CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ n i 0)))
      Complex.arg a.1.1-SourceCommonPhasePaths.relativePhase a.1/2=0):
    ZeroAnchoredGlobalPhaseResidualData q L δ tin S C Cres n N Ω μ:=by
  dsimp only [HierarchySourceGlobalPhaseResidualC1.GlobalPhaseResidualData,
    ZeroAnchoredGlobalPhaseResidualData] at *
  refine ⟨hg.1,hg.2.1,hg.2.2.1,?_⟩
  refine Exists.imp ?_ hg.2.2.2
  intro Φ h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.1.trans h0,h.2.2.2⟩

private theorem forget_residual {q L δ tin S C Cres:ℝ} {n N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hg:ZeroAnchoredGlobalPhaseResidualData q L δ tin S C Cres n N Ω μ):
    ZeroAnchoredGlobalPhaseData q L δ tin S C n N Ω μ:=by
  dsimp only [ZeroAnchoredGlobalPhaseResidualData,ZeroAnchoredGlobalPhaseData] at *
  refine ⟨hg.1,hg.2.1,hg.2.2.1,?_⟩
  refine Exists.imp ?_ hg.2.2.2
  intro Φ h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep
  exact (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep).1

/-- OUTPUT only: both original histories on a genuine lower source prefix. -/
def SelectedResidualCapability (q L B δ Cphase Cres:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀tin S:ℝ,0≤tin→0≤S→
    0<tin+Scales.tau q L n*S→tin+Scales.tau q L n*S≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L n) 1 (μ 1 n i t)))∈SourceQuietChartClosure.sourceBox)→
    ∀h:Fin 2,ZeroAnchoredGlobalPhaseResidualData q L δ tin S Cphase Cres n N (Ω h) (μ h)

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Cres,hCres,Cphase,hCphase,hGlobal⟩:=HierarchySourceGlobalPhaseResidualC1.exists_bound
  obtain ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=
    HierarchyQuietSelectedInitialComparisonC1.exists_constants hq hCfr hStar0 hc hcmax ε hε
      hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant (2*Cquiet)
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison⟩:=hFamilies N
  refine ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,?_⟩
  have hNew:SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u eQ eT:=by
    rcases hQuiet with ⟨hCon,hQTag,hQPart,hQFactory,hQMom,hQC,hQU,hQinit,hPrefix,hQguard,hQGeometry⟩
    dsimp only [SelectedResidualCapability]
    intro ψ n hn tin S htin hS hPos hEnd hBoxT
    let μQ:=QuietHierarchyInitialCarrier.tag eQ pquiet
    let μT:=TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μQ0:=QuietHierarchyInitialCarrier.initialTag q L Bquiet pquiet
    let μT0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L Bquiet pquiet (u 0) ψ
    obtain ⟨hQflow,hQtrΩ,hQ1,hQTop,hQpartition,hQtr,hQprops,_⟩:=
      QuietHierarchyFiniteTagDataC1.properties hQTag hPrefix pquiet
    obtain ⟨hTflow,hTtrΩ,hT1,hTTop,hTpartition,hTtr,hTprops,_⟩:=
      TriggeredHierarchyFiniteTagDataC1.properties pquiet (u 0) hTop.2.1 ψ
    have hnN:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
    have hBoxQ:∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μQ n i t)))∈
          SourceQuietChartClosure.sourceBox:=by
      intro t ht
      exact interior_subset (hQGeometry t ⟨ht.1,ht.2.trans hEnd⟩ n).1
    have hQGlobal:HierarchySourceGlobalPhaseResidualC1.GlobalPhaseResidualData q L δ tin S Cphase Cres n N
        (eQ pquiet).vorticity μQ:=
      (hGlobal (T:=1) (S:=S) (tin:=tin) zero_lt_one hq hNumeric.1 hNumeric.2.1 hδ hδmax hnN hS htin hEnd
        hQflow hQtrΩ hQ1 hQTop μQ μQ0 (fun k hk i=>hQtr k i)
        (Eventually.of_forall (fun y=>congrFun hQpartition y))
        (fun k hk i=>(hQprops k hk i).1) (fun k hk i=>(hQprops k hk i).2.1)
        (fun k hk i=>(hQprops k hk i).2.2.1) (fun k hk i=>(hQprops k hk i).2.2.2.1)
        (fun k hk i=>(hQprops k hk i).2.2.2.2.1) (fun k hk i=>(hQprops k hk i).2.2.2.2.2)).2 hPos hBoxQ
    have hTGlobal:HierarchySourceGlobalPhaseResidualC1.GlobalPhaseResidualData q L δ tin S Cphase Cres n N
        (eT ψ).vorticity μT:=
      (hGlobal (T:=1) (S:=S) (tin:=tin) zero_lt_one hq hNumeric.1 hNumeric.2.1 hδ hδmax hnN hS htin hEnd
        hTflow hTtrΩ hT1 hTTop μT μT0 (fun k hk i=>hTtr k i)
        (Eventually.of_forall (fun y=>congrFun hTpartition y))
        (fun k hk i=>(hTprops k hk i).1) (fun k hk i=>(hTprops k hk i).2.1)
        (fun k hk i=>(hTprops k hk i).2.2.1) (fun k hk i=>(hTprops k hk i).2.2.2.1)
        (fun k hk i=>(hTprops k hk i).2.2.2.2.1) (fun k hk i=>(hTprops k hk i).2.2.2.2.2)).2 hPos hBoxT
    intro h
    fin_cases h
    · apply zero_anchor hQGlobal
      exact (((hComparison ψ).2.2.2 n hn).2.2.2 0).2
    · apply zero_anchor hTGlobal
      exact (((hComparison ψ).2.2.2 n hn).2.2.2 1).2
  refine ⟨?_,hNew⟩
  dsimp only [SelectedPhaseCapability]
  intro ψ n hn tin S htin hS hPos hEnd hBoxT h
  exact forget_residual (hNew ψ n hn tin S htin hS hPos hEnd hBoxT h)

end EulerLean.Patch.HierarchyQuietSelectedGlobalPhaseResidualC1
