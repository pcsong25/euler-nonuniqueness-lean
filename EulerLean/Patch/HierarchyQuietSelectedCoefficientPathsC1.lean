import EulerLean.Patch.HierarchyQuietSelectedAngularPatchC1
import EulerLean.Patch.SourcePhaseCoefficientPaths

/-! Actual phase-column continuity on the SAME selected quiet/triggered
lifts, retaining the full native interval and all quiet-patch outputs. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedCoefficientPathsC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

/-- OUTPUT only: the literal columns depend only on the actual AUV paths. -/
def CoefficientPathsData (q L tin S:ℝ) (n:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let γ:=fun h s=>CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i (time tin τ s))))
  let a:=fun h s=>(Intrinsic.A (γ h s).1.1 (γ h s).1.2,
    ActualSaddle.U (γ h s).1.1 (γ h s).1.2,ActualSaddle.V (γ h s).1.1 (γ h s).1.2)
  ContinuousOn (fun s=>SourcePhaseRateDifference.coefficientA (a 1 s) (a 0 s)) (Icc (-(tin/τ)) S) ∧
  ContinuousOn (fun s=>SourcePhaseRateDifference.coefficientU (a 1 s) (a 0 s)) (Icc (-(tin/τ)) S) ∧
  ContinuousOn (fun s=>SourcePhaseRateDifference.coefficientV (a 1 s) (a 0 s)) (Icc (-(tin/τ)) S)

/-- OUTPUT only: ENTIRE parent witness packet and the same paths' C0 columns. -/
def CoefficientRelativePhaseData (q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ : ℝ) (n N : ℕ)
    (Ω : Fin 2→ℝ→Plane→ℝ) (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s j=>centers (ν h) j s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  ∃Φ:Fin 2→ℝ→ℝ,(∀h,PhaseWitnessData q L δ tin S Cphase Cres n N (Ω h) (μ h) (Φ h)) ∧ (
    let Θ:=fun h s=>Φ h (time tin τ s)
    let ΔΘ:=fun s=>Θ 1 s-Θ 0 s
    AbsolutelyContinuousOnInterval ΔΘ (-s0) S ∧ ContinuousOn ΔΘ (Icc (-s0) S) ∧
    ContDiffOn ℝ 1 ΔΘ (Ioo (-s0) S) ∧ ΔΘ (-s0)=0 ∧
    ∀s∈Ioo (-s0) S,∀Z:Fin 2→Plane,∀r ell:ℝ,
      0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀h,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k j (time tin τ s) x=0)→
      (∀h j,centers (μ h n) j (time tin τ s)∈Metric.closedBall
        (Z h+(Scales.R L n:Plane)) (δ*Scales.R L n))→
      (∀h j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) j s) r→ν h j s x=0)→
      (∀h i j,j≠i→ell≤‖centers (ν h) i s-centers (ν h) j s‖)→
      let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
        ((Intrinsic.A (γ h s).1.1 (γ h s).1.2,ActualSaddle.U (γ h s).1.1 (γ h s).1.2,
          ActualSaddle.V (γ h s).1.1 (γ h s).1.2),(Θ h s,(γ h s).2))
      let m:=fun h=>Vortex.centroid (y h s 0) (y h s 1) (y h s 2) (y h s 3)
      let Fℓ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) s (m h)
      let Fᵤ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength (μ h)) s (m h)
      let Pℓ:=fun h=>SourcePhaseProjection.projected (p h) (Fℓ h)
      let Pᵤ:=fun h=>SourcePhaseProjection.projected (p h) (Fᵤ h)
      let e:=fun h j=>deriv (centroid (ν h j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s j
      let E:=fun h=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r)
        (centers (ν h)) (Vn h) s)*(∑j,CorrectedEnergyStatic.variance (ν h j s))
      let ρ:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
        (Pℓ 1-Pℓ 0)+(Pᵤ 1-Pᵤ 0)+
        (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
      let R:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
        SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
        SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)+ρ
      (∀h,SourcePhaseProjection.projected (p h) (fun x=>Vn h s (m h+x))=Pℓ h+Pᵤ h) ∧
      |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1|≤Clinear ∧
      HasDerivAt ΔΘ R s ∧ deriv ΔΘ s=R ∧
      |ρ|≤Cquad*((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
        ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
          SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)+
        |Pℓ 1-Pℓ 0|+|Pᵤ 1-Pᵤ 0|+Cres*(E 1+E 0)) ∧
    ScaledQueryData q L tin S Cscaled Cevt n μ Φ ∧
    QuietAngularPatchData q L r tin S CpatchQ n (Ω 0) (μ 0) (Φ 0) ∧
    CoefficientPathsData q L tin S n μ

private theorem forget_five {α:Type*} {P Q R W V:α→Prop}
    (h:∃x,P x ∧ Q x ∧ R x ∧ W x ∧ V x):∃x,P x ∧ Q x ∧ R x ∧ W x:=
  h.imp (fun _ hx=>⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)

private theorem attach_five {α:Type*} {P Q R W V:α→Prop}
    (h:∃x,P x ∧ Q x ∧ R x ∧ W x) (hV:∀x,P x→V x):∃x,P x ∧ Q x ∧ R x ∧ W x ∧ V x:=
  h.imp (fun x hx=>⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,hV x hx.1⟩)

private theorem forget_coefficients {q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ:ℝ}
    {n N:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (h:CoefficientRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ):
    QuietPatchRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ:=
  forget_five h

private theorem append_coefficients {q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ:ℝ}
    {n N:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (hBox:∀h,∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))∈SourceQuietChartClosure.sourceBox)
    (h:QuietPatchRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ):
    CoefficientRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ:=by
  apply attach_five h
  intro Φ hWitness
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let H:=tin+τ*S
  let γp:=fun h t=>CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))
  have hPhysical (h:Fin 2):ContinuousOn (γp h) (Icc (0:ℝ) H):=by
    have hAC:AbsolutelyContinuousOnInterval (γp h) 0 H:=(hWitness h).2.1
    exact hAC.continuousOn.mono Icc_subset_uIcc
  have hClock:Continuous (fun s:ℝ=>time tin τ s):=
    continuous_const.add (continuous_const.mul continuous_id)
  have hImage (s:ℝ) (hs:s∈Icc (-(tin/τ)) S):time tin τ s∈Icc (0:ℝ) H:=by
    have hτ:0<τ:=Scales.tau_pos q L n
    constructor
    · have hh:=mul_le_mul_of_nonneg_left hs.1 hτ.le
      rw [mul_neg,mul_div_cancel₀ _ hτ.ne'] at hh
      change 0≤tin+τ*s
      linarith only [hh]
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
  have hNative (h:Fin 2):ContinuousOn (fun s=>γp h (time tin τ s)) (Icc (-(tin/τ)) S):=
    (hPhysical h).comp hClock.continuousOn hImage
  have hColumns:=SourcePhaseCoefficientPaths.continuousOn_coefficients
    (fun s=>γp 1 (time tin τ s)) (fun s=>γp 0 (time tin τ s)) (hNative 1) (hNative 0)
    (fun s hs=>hBox 1 _ (hImage s hs)) (fun s hs=>hBox 0 _ (hImage s hs))
  exact hColumns

def SelectedCoefficientPathsCapability (q L B δ Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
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
    CoefficientRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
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
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT   :=by
  obtain ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedAngularPatchC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch⟩:=hFamilies N
  have hNew:SelectedCoefficientPathsCapability q L (HierarchyQuietUnstableFacesC1.referenceConstant (2*Cquiet))
      δ Cphase Cres Cquad Clinear Cscaled (eventConstant (2*Cquiet)) rn
      (patchConstant (2*Cquiet) Cres) N pquiet u eQ eT:=by
    dsimp only [SelectedCoefficientPathsCapability]
    intro ψ n hn tin S htin hS hPos hEnd hBoxT
    apply append_coefficients ?_ (hPatch ψ n hn tin S htin hS hPos hEnd hBoxT)
    intro h t ht
    fin_cases h
    · exact interior_subset ((hQuiet.2.2.2.2.2.2.2.2.2.2) t ⟨ht.1,ht.2.trans hEnd⟩ n).1
    · exact hBoxT t ht
  refine ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,?_,hNew⟩
  dsimp only [SelectedQuietPatchCapability]
  intro ψ n hn tin S htin hS hPos hEnd hBoxT
  exact forget_coefficients (hNew ψ n hn tin S htin hS hPos hEnd hBoxT)

end EulerLean.Patch.HierarchyQuietSelectedCoefficientPathsC1
