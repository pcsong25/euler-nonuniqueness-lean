import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1
import EulerLean.Patch.SelectedFineTriangularWeightedRemainderC1

/-! Actual old24th extraction and weighted-query application.
The old selected capability is queried ONCE.  Both complete original witness
packets are retained, not only the fields used below.  The static Cf property
is fixed before that query.  No selected factory is called in this file.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineTriangularSameCapHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedAlignedMeanC1 SelectedFineTriangularComparisonHelper
open SelectedFineTriangularWeightedRemainderHelper QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

/-- Transparent logical wrapper: its body is the ENTIRE proposition proved by h. -/
private def proofProposition {P:Prop} (_h:P):Prop:=P

theorem weighted_from_same_selected_cap
    {Cf Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy
      CphaseLower Ccompare Cproj Cp Cchart Cpatch Λ Cgraph τStar J Cphase Cres Cquad Clinear
      Cscaled Cevt CpatchQ epsilon:ℝ}
    (hCf:0<Cf) (hJac:ShapeJacobianBounds Cf) (hCq:0≤CqShape) (hL:0≤L)
    (hStatic:CoarseInternalQuadraticCapability Ccentral CqShape CqPhase)
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁
      (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hCap:SelectedAlignedFineSharpPatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction
      Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch Λ Cgraph τStar J
      Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ epsilon N p u eQ eT)
    (ψ:ℝ) (n:Fin (N+1)) (hn:(n:ℕ)<N) (T:ℝ) (hT:0<T) (hEnd:T≤1):
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    ∀(hMacro:∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)
      (hBox:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM
        (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)
      (hCore:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)
      (hHighGap:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
        (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)
      (hHighCore:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64)),
    let hQuery:=hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
    let Φ:=Classical.choose hQuery
    let hΦ:=Classical.choose_spec hQuery
    let G:=Classical.choose hΦ.2.2.2
    let hG:=Classical.choose_spec hΦ.2.2.2
    SelectedAlignedFineSharpPatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction
      Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch Λ Cgraph τStar J
      Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ epsilon N p u eQ eT ∧
    proofProposition hΦ ∧ proofProposition hG ∧
    ∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
      (∀j:Fin (n:ℕ),t/Scales.tau q L j≤τStar)→
      ShapeJacobianBounds Cf ∧ ActualParameterJetsData q L T n N Ω μ Φ ∧
      ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
      ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
      ActualFinePatchSizeData q L (2*rn) t n Ω μ ∧
      FineTriangularData q L T t tinObs sObs n N Ω μ Φ ∧
      FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L (1/4) Λ t n N Ω μ Φ G:=by
  dsimp only
  intro hMacro hBox hCore hHighGap hHighCore
  let hQuery:=hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let Φ:=Classical.choose hQuery
  let hΦ:=Classical.choose_spec hQuery
  let G:=Classical.choose hΦ.2.2.2
  let hG:=Classical.choose_spec hΦ.2.2.2
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hOld26:=hG.1
  have hJets:ActualParameterJetsData q L T n N Ω μ Φ:=
    hOld26.2.2.2.2.2.2.2.2.1
  have hLower:ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G:=
    hOld26.2.2.2.1
  have hScaled:ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)):=
    (hΦ.1 (Fin.last n)).2.2.1
  -- This is old24, BEFORE the independent new27 Loff-only estimate.
  have h24:=hOld26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hCap,hΦ,hG,?_⟩
  intro t ht tinObs sObs hObs hClock
  have hAt:=h24 t ht
  have hPatch:ActualFinePatchSizeData q L (2*rn) t n Ω μ:=by
    refine ⟨fun h=>?_,hAt.2.2.1⟩
    have hOne:=hAt.1.1 h
    exact ⟨hOne.2.2.2.2.1,hOne.2.2.2.2.2.1,
      hOne.2.2.2.2.2.2.1,hOne.2.2.2.2.2.2.2.2.1⟩
  have hParam (h:Fin 2):
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        FullChartSmooth.inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t):=by
    have hRows:=hΦ.2.2.1 t (Ioo_subset_Icc_self ht) h (Fin.last n)
    -- Physical AND normalized first moments are retained before parameter use.
    have hBothFirst:=hRows.1
    exact hRows.2
  exact weighted_remainder_at hCf hJac hCq hL hStatic hn.le Ω μ Φ G hJets hScaled hLower
    hPatch ht hObs hClock hParam

end EulerLean.Patch.SelectedFineTriangularSameCapHelper
